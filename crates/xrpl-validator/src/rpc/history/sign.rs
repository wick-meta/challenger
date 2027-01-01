//! Local `sign` RPC and single-hop pathfind helpers.

use super::*;

const DEFAULT_SIGN_MAX_FEE_DROPS: u64 = 1_000_000;
pub(super) const ED25519_SEED_PREFIX: [u8; 3] = [0x01, 0xE1, 0x4B];

/// Decodes a Base58Check XRPL seed (`0x21` family seed `s...` or `0x01E14B` Ed25519 seed `sEd...`).
/// Returns `(Seed, is_ed25519_scoped_seed)`.
pub(crate) fn decode_xrpl_base58_seed(
    encoded: &str,
) -> Result<(xrpl_crypto::Seed, bool), RpcError> {
    if let Ok(seed) = xrpl_crypto::Seed::from_base58(encoded) {
        return Ok((seed, false));
    }
    if encoded.is_empty() || encoded.len() > 64 {
        return Err(RpcError::invalid_params("badSeed: invalid base58 seed"));
    }
    let alpha = xrpl_crypto::XRPL_ALPHABET;
    let bytes = encoded.as_bytes();
    let leading_zeros = bytes.iter().take_while(|&&b| b == alpha[0]).count();
    let cap = bytes.len() * 733 / 1000 + 1;
    let mut tail_buf = vec![0u8; cap];
    let mut active_len = 0usize;
    for &ch in &bytes[leading_zeros..] {
        let Some(pos) = alpha.iter().position(|&a| a == ch) else {
            wipe_bytes(&mut tail_buf);
            return Err(RpcError::invalid_params("badSeed: invalid base58 seed"));
        };
        let mut carry = pos as u32;
        let mut i = 0usize;
        while i < active_len || carry != 0 {
            let idx = cap - 1 - i;
            carry += 58 * u32::from(tail_buf[idx]);
            tail_buf[idx] = (carry & 0xFF) as u8;
            carry >>= 8;
            i += 1;
        }
        active_len = i;
    }
    let first_non_zero = tail_buf
        .iter()
        .position(|&b| b != 0)
        .unwrap_or(tail_buf.len());
    let tail = &tail_buf[first_non_zero..];
    let mut raw = Vec::with_capacity(leading_zeros + tail.len());
    raw.resize(leading_zeros, 0u8);
    raw.extend_from_slice(tail);
    wipe_bytes(&mut tail_buf);

    let res = if raw.len() == 23 && raw[..3] == ED25519_SEED_PREFIX {
        let h1 = xrpl_crypto::sha256(&raw[..19]);
        let h2 = xrpl_crypto::sha256(&h1);
        if raw[19..23] == h2[..4] {
            let mut entropy = [0u8; 16];
            entropy.copy_from_slice(&raw[3..19]);
            let seed = xrpl_crypto::Seed::from_bytes(entropy);
            wipe_bytes(&mut entropy);
            Ok((seed, true))
        } else {
            Err(RpcError::invalid_params("badSeed: invalid base58 seed"))
        }
    } else {
        Err(RpcError::invalid_params("badSeed: invalid base58 seed"))
    };
    wipe_bytes(&mut raw);
    res
}

/// Admin-gated offline/autofill transaction signing (`sign` RPC, matching `rippled`).
///
/// Separates `seed` (strict Base58), `passphrase`, `secret` (Base58 if `'s'`-prefixed without
/// passphrase fallback; passphrase otherwise), and `seed_hex`. Caps `Fee` at 1 XRP (`1,000,000`
/// drops) unless overridden via `max_fee_drops` or `fee_mult_max`, and injects `NetworkID` when
/// `network_id > 1024`.
fn validate_and_normalize_sign_fee(
    params: &Value,
    tx_json: &mut serde_json::Map<String, Value>,
    allow_default: bool,
) -> Result<(), RpcError> {
    if allow_default && !tx_json.contains_key("Fee") {
        tx_json.insert("Fee".to_owned(), json!("12"));
    }
    let fee_val = tx_json
        .get("Fee")
        .ok_or_else(|| RpcError::invalid_params("Missing `Fee` in `tx_json`"))?;
    let fee_drops: u64 = match fee_val {
        Value::String(s) => s
            .parse::<u64>()
            .map_err(|_| RpcError::invalid_params("Invalid `Fee` drops string"))?,
        Value::Number(n) => {
            let d = n
                .as_u64()
                .ok_or_else(|| RpcError::invalid_params("Invalid `Fee` drops integer"))?;
            tx_json.insert("Fee".to_owned(), json!(d.to_string()));
            d
        }
        _ => return Err(RpcError::invalid_params("Invalid `Fee` in `tx_json`")),
    };
    let max_fee_drops: u64 = if let Some(v) = params.get("max_fee_drops") {
        v.as_u64()
            .or_else(|| v.as_str().and_then(|s| s.parse().ok()))
            .ok_or_else(|| RpcError::invalid_params("Invalid `max_fee_drops`"))?
    } else if let Some(mult) = params.get("fee_mult_max").and_then(Value::as_u64) {
        let div = params
            .get("fee_div_max")
            .and_then(Value::as_u64)
            .unwrap_or(1)
            .max(1);
        12u64.saturating_mul(mult) / div
    } else {
        DEFAULT_SIGN_MAX_FEE_DROPS
    };
    if fee_drops > max_fee_drops {
        return Err(RpcError::invalid_params(format!(
            "Fee {fee_drops} drops exceeds safety cap of {max_fee_drops} drops (pass `max_fee_drops` to override)"
        )));
    }
    Ok(())
}

fn inject_network_id(tx_json: &mut serde_json::Map<String, Value>, network_id: Option<u32>) {
    if let Some(nid) = network_id.filter(|&n| n > 1024) {
        tx_json
            .entry("NetworkID".to_owned())
            .or_insert_with(|| json!(nid));
    }
}

pub fn sign_rpc(
    params: &Value,
    state_snap: Option<(&LedgerHeader, &StateSnapshot)>,
    network_id: Option<u32>,
) -> Result<Value, RpcError> {
    let mut tx_json = params
        .get("tx_json")
        .and_then(Value::as_object)
        .cloned()
        .ok_or_else(|| RpcError::invalid_params("Missing `tx_json` object"))?;

    // Normalize RPC v2 `DeliverMax` alias -> `Amount`, rejecting conflicting values.
    if let Some(deliver_max) = tx_json.remove("DeliverMax") {
        match tx_json.get("Amount") {
            Some(amount) if amount != &deliver_max => {
                return Err(RpcError::invalid_params(
                    "tx_json specifies both `Amount` and `DeliverMax` with different values",
                ));
            }
            Some(_) => {}
            None => {
                tx_json.insert("Amount".to_owned(), deliver_max);
            }
        }
    }

    let (seed, key_type) = resolve_seed_and_key_type(params, false)?;

    let (pk, sk) = seed
        .derive_account_keypair(key_type)
        .map_err(|e| RpcError::invalid_params(format!("Key derivation failed: {e}")))?;
    let derived_account = pk.account_id();

    if !tx_json.contains_key("Account") {
        tx_json.insert("Account".to_owned(), json!(derived_account.to_base58()));
    }
    validate_and_normalize_sign_fee(params, &mut tx_json, true)?;
    inject_network_id(&mut tx_json, network_id);

    if !tx_json.contains_key("Sequence") && !tx_json.contains_key("TicketSequence") {
        let acct_str = tx_json
            .get("Account")
            .and_then(Value::as_str)
            .ok_or_else(|| RpcError::invalid_params("Invalid `Account` in `tx_json`"))?;
        let acct = AccountId::from_base58(acct_str)
            .map_err(|_| RpcError::invalid_params("Malformed `Account` in `tx_json`"))?;
        let seq = state_snap
            .and_then(|(_, snap)| snap.get(&Keylet::account(&acct).key.0).ok().flatten())
            .and_then(|raw| deserialize(&raw).ok())
            .and_then(|obj| obj.get_u32(&sf::SEQUENCE))
            .ok_or_else(|| {
                RpcError::invalid_params(
                    "Missing `Sequence` in `tx_json` (account not found in validated state)",
                )
            })?;
        tx_json.insert("Sequence".to_owned(), json!(seq));
    }

    let mut tx = xrpl_codec::stobject_from_json(&Value::Object(tx_json))
        .map_err(|e| RpcError::invalid_params(format!("Invalid `tx_json`: {e}")))?;
    xrpl_codec::sign_transaction(&mut tx, pk.as_public_key(), sk.as_secret_key())
        .map_err(|e| RpcError::invalid_params(format!("Signing failed: {e}")))?;
    let blob = xrpl_codec::serialize(&tx)
        .map_err(|e| RpcError::invalid_params(format!("Serialization failed: {e}")))?;
    let tx_id = xrpl_codec::transaction_id(&tx)
        .map_err(|e| RpcError::invalid_params(format!("Hash failed: {e}")))?;
    let mut signed_json = stobject_to_json(&tx).map_err(syntax)?;
    if let Some(obj) = signed_json.as_object_mut() {
        obj.insert("hash".to_owned(), json!(tx_id.to_string()));
    }

    Ok(json!({
        "status": "success",
        "tx_blob": hex::encode_upper(blob),
        "tx_json": signed_json,
    }))
}

fn wipe_bytes(buf: &mut [u8]) {
    buf.fill(0);
    std::hint::black_box(buf);
}

fn resolve_seed_and_key_type(
    params: &Value,
    allow_random: bool,
) -> Result<(xrpl_crypto::Seed, xrpl_crypto::KeyType), RpcError> {
    let explicit_key_type = match params.get("key_type") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => match s.as_str() {
            "secp256k1" => Some(xrpl_crypto::KeyType::Secp256k1),
            "ed25519" => Some(xrpl_crypto::KeyType::Ed25519),
            other => {
                return Err(RpcError::invalid_params(format!(
                    "Unsupported `key_type`: {other}"
                )));
            }
        },
        Some(_) => {
            return Err(RpcError::invalid_params("`key_type` must be a string"));
        }
    };

    let provided_count = ["seed_hex", "seed", "passphrase", "secret"]
        .iter()
        .filter(|k| params.get(**k).is_some())
        .count();
    if provided_count > 1 {
        return Err(RpcError::invalid_params(
            "Specify only one of `seed`, `seed_hex`, `passphrase`, or `secret`",
        ));
    }

    let (seed, is_ed25519_seed) = if let Some(v) = params.get("seed_hex") {
        let hex_str = v
            .as_str()
            .ok_or_else(|| RpcError::invalid_params("`seed_hex` must be a string"))?;
        let mut bytes = hex::decode(hex_str.trim())
            .map_err(|_| RpcError::invalid_params("Invalid `seed_hex`"))?;
        let arr_res: Result<[u8; 16], _> = bytes.as_slice().try_into();
        wipe_bytes(&mut bytes);
        let mut arr = arr_res
            .map_err(|_| RpcError::invalid_params("`seed_hex` must be 16 bytes (32 hex chars)"))?;
        let seed = xrpl_crypto::Seed::from_bytes(arr);
        wipe_bytes(&mut arr);
        (seed, false)
    } else if let Some(v) = params.get("seed") {
        let s = v
            .as_str()
            .ok_or_else(|| RpcError::invalid_params("`seed` must be a string"))?
            .trim();
        decode_xrpl_base58_seed(s)?
    } else if let Some(v) = params.get("passphrase") {
        let s = v
            .as_str()
            .ok_or_else(|| RpcError::invalid_params("`passphrase` must be a string"))?;
        if s.is_empty() {
            return Err(RpcError::invalid_params("badSeed: empty passphrase"));
        }
        (xrpl_crypto::Seed::from_passphrase(s), false)
    } else if let Some(v) = params.get("secret") {
        let s = v
            .as_str()
            .ok_or_else(|| RpcError::invalid_params("`secret` must be a string"))?
            .trim();
        if s.is_empty() {
            return Err(RpcError::invalid_params("badSeed: empty secret"));
        }
        if s.starts_with('s') {
            decode_xrpl_base58_seed(s)?
        } else {
            (xrpl_crypto::Seed::from_passphrase(s), false)
        }
    } else if allow_random {
        (xrpl_crypto::Seed::random(), false)
    } else {
        return Err(RpcError::invalid_params(
            "Missing `secret`, `seed`, `passphrase`, or `seed_hex`",
        ));
    };

    let key_type = if is_ed25519_seed {
        if explicit_key_type == Some(xrpl_crypto::KeyType::Secp256k1) {
            return Err(RpcError::invalid_params(
                "badSeed: Ed25519 seed (`sEd...`) cannot be used with `key_type: secp256k1`",
            ));
        }
        xrpl_crypto::KeyType::Ed25519
    } else {
        explicit_key_type.unwrap_or(xrpl_crypto::KeyType::Secp256k1)
    };
    Ok((seed, key_type))
}

fn encode_ed25519_base58_seed(entropy: &[u8; 16]) -> String {
    let mut payload = [0u8; 23];
    payload[..3].copy_from_slice(&ED25519_SEED_PREFIX);
    payload[3..19].copy_from_slice(entropy);
    let h1 = xrpl_crypto::sha256(&payload[..19]);
    let h2 = xrpl_crypto::sha256(&h1);
    payload[19..23].copy_from_slice(&h2[..4]);

    let alpha = xrpl_crypto::XRPL_ALPHABET;
    let leading_zeros = payload.iter().take_while(|&&b| b == 0).count();
    let mut digits = vec![0u8; payload.len() * 138 / 100 + 1];
    let mut len = 0usize;
    for &b in &payload[leading_zeros..] {
        let mut carry = u32::from(b);
        let mut i = 0usize;
        while i < len || carry != 0 {
            let idx = digits.len() - 1 - i;
            carry += 256 * u32::from(digits[idx]);
            digits[idx] = (carry % 58) as u8;
            carry /= 58;
            i += 1;
        }
        len = i;
    }
    wipe_bytes(&mut payload);
    let start = digits.len() - len;
    let mut out = String::with_capacity(leading_zeros + len);
    for _ in 0..leading_zeros {
        out.push(alpha[0] as char);
    }
    for &d in &digits[start..] {
        out.push(alpha[d as usize] as char);
    }
    wipe_bytes(&mut digits);
    out
}

/// Admin-gated keypair generator (`wallet_propose` RPC, matching `rippled`).
pub fn wallet_propose_rpc(params: &Value) -> Result<Value, RpcError> {
    let (seed, key_type) = resolve_seed_and_key_type(params, true)?;
    let (pk, _sk) = seed
        .derive_account_keypair(key_type)
        .map_err(|e| RpcError::invalid_params(format!("Key derivation failed: {e}")))?;
    let account_id = pk.account_id().to_base58();
    let pk_bytes = pk.as_bytes();
    let public_key_hex = hex::encode_upper(pk_bytes);
    let public_key = xrpl_crypto::AccountPublicKey::from_slice(pk_bytes)
        .map_or_else(|_| public_key_hex.clone(), |apk| apk.to_base58());
    let master_seed_hex = hex::encode_upper(seed.as_bytes());
    let master_seed = match key_type {
        xrpl_crypto::KeyType::Ed25519 => encode_ed25519_base58_seed(seed.as_bytes()),
        xrpl_crypto::KeyType::Secp256k1 => seed.to_base58().to_string(),
    };
    let key_type_str = match key_type {
        xrpl_crypto::KeyType::Ed25519 => "ed25519",
        xrpl_crypto::KeyType::Secp256k1 => "secp256k1",
    };
    Ok(json!({
        "status": "success",
        "account_id": account_id,
        "key_type": key_type_str,
        // Match xrpld: the RFC-1751 (S/KEY) human-readable form of the 16-byte master seed.
        "master_key": rfc1751::english_from_key(seed.as_bytes()),
        "master_seed": master_seed,
        "master_seed_hex": master_seed_hex,
        "public_key": public_key,
        "public_key_hex": public_key_hex,
    }))
}

/// Admin-gated offline multi-signing (`sign_for` RPC, matching `rippled`).
pub fn sign_for_rpc(params: &Value, network_id: Option<u32>) -> Result<Value, RpcError> {
    let account_str = params
        .get("account")
        .and_then(Value::as_str)
        .ok_or_else(|| RpcError::invalid_params("Missing `account` string"))?;
    let signing_account = xrpl_crypto::AccountId::from_base58(account_str)
        .map_err(|_| RpcError::invalid_params("Malformed `account` address"))?;

    let mut tx_json = params
        .get("tx_json")
        .and_then(Value::as_object)
        .cloned()
        .ok_or_else(|| RpcError::invalid_params("Missing `tx_json` object"))?;

    let (seed, key_type) = resolve_seed_and_key_type(params, false)?;
    let (pk, sk) = seed
        .derive_account_keypair(key_type)
        .map_err(|e| RpcError::invalid_params(format!("Key derivation failed: {e}")))?;

    // XRPL multi-signing requires an empty `SigningPubKey`.
    match tx_json.get("SigningPubKey") {
        None => {
            tx_json.insert("SigningPubKey".to_owned(), json!(""));
        }
        Some(Value::String(s)) if s.is_empty() => {}
        Some(_) => {
            return Err(RpcError::invalid_params(
                "Multi-signing requires empty `SigningPubKey`",
            ));
        }
    }
    if tx_json.contains_key("TxnSignature") {
        return Err(RpcError::invalid_params(
            "Multi-signing transaction must not contain `TxnSignature`",
        ));
    }
    validate_and_normalize_sign_fee(params, &mut tx_json, false)?;
    let Some(seq) = tx_json
        .get("Sequence")
        .and_then(Value::as_u64)
        .and_then(|v| u32::try_from(v).ok())
    else {
        return Err(RpcError::invalid_params(
            "Missing or invalid `Sequence` in `tx_json`",
        ));
    };
    if tx_json.contains_key("TicketSequence") && seq != 0 {
        return Err(RpcError::invalid_params(
            "`Sequence` must be 0 when `TicketSequence` is present in `tx_json`",
        ));
    }
    inject_network_id(&mut tx_json, network_id);

    // Strip response-only `hash` field so chained `sign_for` calls work directly on prior output.
    tx_json.remove("hash");

    let existing_signers = match tx_json.remove("Signers") {
        None => Vec::new(),
        Some(Value::Array(arr)) => arr,
        Some(_) => {
            return Err(RpcError::invalid_params("`Signers` must be an array"));
        }
    };

    let tx_obj = xrpl_codec::stobject_from_json(&Value::Object(tx_json.clone()))
        .map_err(|e| RpcError::invalid_params(format!("Invalid `tx_json`: {e}")))?;
    let Some(tx_account) = tx_obj.get_account(&sf::ACCOUNT) else {
        return Err(RpcError::invalid_params("Missing `Account` in `tx_json`"));
    };
    if tx_account == signing_account {
        return Err(RpcError::invalid_params(
            "Multi-signing `account` must not equal `tx_json.Account`",
        ));
    }
    let sig = xrpl_codec::multisign_transaction(
        &tx_obj,
        &signing_account,
        pk.as_public_key(),
        sk.as_secret_key(),
    )
    .map_err(|e| RpcError::invalid_params(format!("Multi-signing failed: {e}")))?;

    let new_signer = json!({
        "Signer": {
            "Account": signing_account.to_base58(),
            "SigningPubKey": hex::encode_upper(pk.as_bytes()),
            "TxnSignature": hex::encode_upper(sig.as_bytes()),
        }
    });

    // Merge with any existing Signers (replacing duplicate Account), sorted ascending by raw AccountId bytes.
    let mut signer_map: std::collections::BTreeMap<[u8; 20], Value> =
        std::collections::BTreeMap::new();
    for entry in existing_signers {
        let Some(signer_obj) = entry.get("Signer").and_then(Value::as_object) else {
            return Err(RpcError::invalid_params(
                "Malformed existing Signer entry (missing Signer object)",
            ));
        };
        let Some(acct_s) = signer_obj.get("Account").and_then(Value::as_str) else {
            return Err(RpcError::invalid_params(
                "Malformed existing Signer entry (missing Signer.Account)",
            ));
        };
        if !signer_obj
            .get("SigningPubKey")
            .and_then(Value::as_str)
            .is_some_and(|s| !s.is_empty())
            || !signer_obj
                .get("TxnSignature")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.is_empty())
        {
            return Err(RpcError::invalid_params(
                "Malformed existing Signer entry (missing SigningPubKey or TxnSignature)",
            ));
        }
        let acct_id = xrpl_crypto::AccountId::from_base58(acct_s)
            .map_err(|_| RpcError::invalid_params("Malformed existing Signer `Account`"))?;
        if acct_id == tx_account {
            return Err(RpcError::invalid_params(
                "Existing Signer `Account` must not equal `tx_json.Account`",
            ));
        }
        signer_map.insert(*acct_id.as_bytes(), entry);
    }
    signer_map.insert(*signing_account.as_bytes(), new_signer);
    if signer_map.len() > 32 {
        return Err(RpcError::invalid_params(
            "Multi-signing supports at most 32 signers",
        ));
    }
    tx_json.insert(
        "Signers".to_owned(),
        Value::Array(signer_map.into_values().collect()),
    );

    let signed_obj = xrpl_codec::stobject_from_json(&Value::Object(tx_json.clone()))
        .map_err(|e| RpcError::invalid_params(format!("Invalid signed `tx_json`: {e}")))?;
    let raw = xrpl_codec::serialize(&signed_obj)
        .map_err(|e| RpcError::invalid_params(format!("Serialization failed: {e}")))?;
    let tx_id = xrpl_codec::transaction_id(&signed_obj)
        .map_err(|e| RpcError::invalid_params(format!("Hash calculation failed: {e}")))?;
    tx_json.insert("hash".to_owned(), json!(hex::encode_upper(tx_id.0)));

    Ok(json!({
        "status": "success",
        "tx_blob": hex::encode_upper(raw),
        "tx_json": Value::Object(tx_json),
    }))
}

#[cfg(test)]
mod sign_for_regression_tests {
    use super::*;

    #[test]
    fn sign_for_rpc_rejects_missing_fee_sequence_nonstring_fields_and_self_signer() {
        let tx_acct = "rHb9CJAWyB4rj91VRWn96DkukG4bwdtyTh";
        let signer_seed = xrpl_crypto::Seed::from_passphrase("multisig-signer-1");
        let (signer_pk, _) = signer_seed
            .derive_account_keypair(xrpl_crypto::KeyType::Secp256k1)
            .unwrap();
        let signer_acct = signer_pk.account_id().to_base58();

        // (a) Missing Fee
        let err = sign_for_rpc(
            &json!({
                "account": signer_acct,
                "passphrase": "multisig-signer-1",
                "tx_json": {
                    "TransactionType": "AccountSet",
                    "Account": tx_acct,
                    "Sequence": 1
                }
            }),
            None,
        )
        .unwrap_err();
        assert_eq!(err.error, "invalidParams");

        // (b) Missing both Sequence and TicketSequence
        let err = sign_for_rpc(
            &json!({
                "account": signer_acct,
                "passphrase": "multisig-signer-1",
                "tx_json": {
                    "TransactionType": "AccountSet",
                    "Account": tx_acct,
                    "Fee": "24"
                }
            }),
            None,
        )
        .unwrap_err();
        assert_eq!(err.error, "invalidParams");

        // (c) Non-string SigningPubKey
        let err = sign_for_rpc(
            &json!({
                "account": signer_acct,
                "passphrase": "multisig-signer-1",
                "tx_json": {
                    "TransactionType": "AccountSet",
                    "Account": tx_acct,
                    "Fee": "24",
                    "Sequence": 1,
                    "SigningPubKey": 123
                }
            }),
            None,
        )
        .unwrap_err();
        assert_eq!(err.error, "invalidParams");

        // (d) Non-string key_type
        let err = sign_for_rpc(
            &json!({
                "account": signer_acct,
                "passphrase": "multisig-signer-1",
                "key_type": 123,
                "tx_json": {
                    "TransactionType": "AccountSet",
                    "Account": tx_acct,
                    "Fee": "24",
                    "Sequence": 1
                }
            }),
            None,
        )
        .unwrap_err();
        assert_eq!(err.error, "invalidParams");

        // (e) Existing Signers containing tx_json.Account
        let err = sign_for_rpc(
            &json!({
                "account": signer_acct,
                "passphrase": "multisig-signer-1",
                "tx_json": {
                    "TransactionType": "AccountSet",
                    "Account": tx_acct,
                    "Fee": "24",
                    "Sequence": 1,
                    "Signers": [{
                        "Signer": {
                            "Account": tx_acct,
                            "SigningPubKey": "03AABB",
                            "TxnSignature": "30440220CCDD"
                        }
                    }]
                }
            }),
            None,
        )
        .unwrap_err();
        assert_eq!(err.error, "invalidParams");

        // (f) TicketSequence without explicit Sequence: 0 is rejected
        let err = sign_for_rpc(
            &json!({
                "account": signer_acct,
                "passphrase": "multisig-signer-1",
                "tx_json": {
                    "TransactionType": "AccountSet",
                    "Account": tx_acct,
                    "Fee": "24",
                    "TicketSequence": 7
                }
            }),
            None,
        )
        .unwrap_err();
        assert_eq!(err.error, "invalidParams");

        // (g) Nonzero Sequence combined with TicketSequence is rejected
        let err = sign_for_rpc(
            &json!({
                "account": signer_acct,
                "passphrase": "multisig-signer-1",
                "tx_json": {
                    "TransactionType": "AccountSet",
                    "Account": tx_acct,
                    "Fee": "24",
                    "Sequence": 1,
                    "TicketSequence": 7
                }
            }),
            None,
        )
        .unwrap_err();
        assert_eq!(err.error, "invalidParams");

        // (h) Valid sign_for with Fee, Sequence: 0, and TicketSequence succeeds
        let ok = sign_for_rpc(
            &json!({
                "account": signer_acct,
                "passphrase": "multisig-signer-1",
                "tx_json": {
                    "TransactionType": "AccountSet",
                    "Account": tx_acct,
                    "Fee": "24",
                    "Sequence": 0,
                    "TicketSequence": 7
                }
            }),
            None,
        )
        .unwrap();
        assert_eq!(ok["status"], "success");
    }
}

/// RFC 1751 (S/KEY) human-readable key encoding, ported verbatim from rippled's
/// `RFC1751.cpp` (`btoe`/`extract`/`getEnglishFromKey`). Used to add the `master_key`
/// field to `wallet_propose`, matching xrpld 3.5.0 byte for byte.
mod rfc1751 {
    static RFC1751_DICT: [&str; 2048] = [
        "A", "ABE", "ACE", "ACT", "AD", "ADA", "ADD", "AGO", "AID", "AIM", "AIR", "ALL", "ALP",
        "AM", "AMY", "AN", "ANA", "AND", "ANN", "ANT", "ANY", "APE", "APS", "APT", "ARC", "ARE",
        "ARK", "ARM", "ART", "AS", "ASH", "ASK", "AT", "ATE", "AUG", "AUK", "AVE", "AWE", "AWK",
        "AWL", "AWN", "AX", "AYE", "BAD", "BAG", "BAH", "BAM", "BAN", "BAR", "BAT", "BAY", "BE",
        "BED", "BEE", "BEG", "BEN", "BET", "BEY", "BIB", "BID", "BIG", "BIN", "BIT", "BOB", "BOG",
        "BON", "BOO", "BOP", "BOW", "BOY", "BUB", "BUD", "BUG", "BUM", "BUN", "BUS", "BUT", "BUY",
        "BY", "BYE", "CAB", "CAL", "CAM", "CAN", "CAP", "CAR", "CAT", "CAW", "COD", "COG", "COL",
        "CON", "COO", "COP", "COT", "COW", "COY", "CRY", "CUB", "CUE", "CUP", "CUR", "CUT", "DAB",
        "DAD", "DAM", "DAN", "DAR", "DAY", "DEE", "DEL", "DEN", "DES", "DEW", "DID", "DIE", "DIG",
        "DIN", "DIP", "DO", "DOE", "DOG", "DON", "DOT", "DOW", "DRY", "DUB", "DUD", "DUE", "DUG",
        "DUN", "EAR", "EAT", "ED", "EEL", "EGG", "EGO", "ELI", "ELK", "ELM", "ELY", "EM", "END",
        "EST", "ETC", "EVA", "EVE", "EWE", "EYE", "FAD", "FAN", "FAR", "FAT", "FAY", "FED", "FEE",
        "FEW", "FIB", "FIG", "FIN", "FIR", "FIT", "FLO", "FLY", "FOE", "FOG", "FOR", "FRY", "FUM",
        "FUN", "FUR", "GAB", "GAD", "GAG", "GAL", "GAM", "GAP", "GAS", "GAY", "GEE", "GEL", "GEM",
        "GET", "GIG", "GIL", "GIN", "GO", "GOT", "GUM", "GUN", "GUS", "GUT", "GUY", "GYM", "GYP",
        "HA", "HAD", "HAL", "HAM", "HAN", "HAP", "HAS", "HAT", "HAW", "HAY", "HE", "HEM", "HEN",
        "HER", "HEW", "HEY", "HI", "HID", "HIM", "HIP", "HIS", "HIT", "HO", "HOB", "HOC", "HOE",
        "HOG", "HOP", "HOT", "HOW", "HUB", "HUE", "HUG", "HUH", "HUM", "HUT", "I", "ICY", "IDA",
        "IF", "IKE", "ILL", "INK", "INN", "IO", "ION", "IQ", "IRA", "IRE", "IRK", "IS", "IT",
        "ITS", "IVY", "JAB", "JAG", "JAM", "JAN", "JAR", "JAW", "JAY", "JET", "JIG", "JIM", "JO",
        "JOB", "JOE", "JOG", "JOT", "JOY", "JUG", "JUT", "KAY", "KEG", "KEN", "KEY", "KID", "KIM",
        "KIN", "KIT", "LA", "LAB", "LAC", "LAD", "LAG", "LAM", "LAP", "LAW", "LAY", "LEA", "LED",
        "LEE", "LEG", "LEN", "LEO", "LET", "LEW", "LID", "LIE", "LIN", "LIP", "LIT", "LO", "LOB",
        "LOG", "LOP", "LOS", "LOT", "LOU", "LOW", "LOY", "LUG", "LYE", "MA", "MAC", "MAD", "MAE",
        "MAN", "MAO", "MAP", "MAT", "MAW", "MAY", "ME", "MEG", "MEL", "MEN", "MET", "MEW", "MID",
        "MIN", "MIT", "MOB", "MOD", "MOE", "MOO", "MOP", "MOS", "MOT", "MOW", "MUD", "MUG", "MUM",
        "MY", "NAB", "NAG", "NAN", "NAP", "NAT", "NAY", "NE", "NED", "NEE", "NET", "NEW", "NIB",
        "NIL", "NIP", "NIT", "NO", "NOB", "NOD", "NON", "NOR", "NOT", "NOV", "NOW", "NU", "NUN",
        "NUT", "O", "OAF", "OAK", "OAR", "OAT", "ODD", "ODE", "OF", "OFF", "OFT", "OH", "OIL",
        "OK", "OLD", "ON", "ONE", "OR", "ORB", "ORE", "ORR", "OS", "OTT", "OUR", "OUT", "OVA",
        "OW", "OWE", "OWL", "OWN", "OX", "PA", "PAD", "PAL", "PAM", "PAN", "PAP", "PAR", "PAT",
        "PAW", "PAY", "PEA", "PEG", "PEN", "PEP", "PER", "PET", "PEW", "PHI", "PI", "PIE", "PIN",
        "PIT", "PLY", "PO", "POD", "POE", "POP", "POT", "POW", "PRO", "PRY", "PUB", "PUG", "PUN",
        "PUP", "PUT", "QUO", "RAG", "RAM", "RAN", "RAP", "RAT", "RAW", "RAY", "REB", "RED", "REP",
        "RET", "RIB", "RID", "RIG", "RIM", "RIO", "RIP", "ROB", "ROD", "ROE", "RON", "ROT", "ROW",
        "ROY", "RUB", "RUE", "RUG", "RUM", "RUN", "RYE", "SAC", "SAD", "SAG", "SAL", "SAM", "SAN",
        "SAP", "SAT", "SAW", "SAY", "SEA", "SEC", "SEE", "SEN", "SET", "SEW", "SHE", "SHY", "SIN",
        "SIP", "SIR", "SIS", "SIT", "SKI", "SKY", "SLY", "SO", "SOB", "SOD", "SON", "SOP", "SOW",
        "SOY", "SPA", "SPY", "SUB", "SUD", "SUE", "SUM", "SUN", "SUP", "TAB", "TAD", "TAG", "TAN",
        "TAP", "TAR", "TEA", "TED", "TEE", "TEN", "THE", "THY", "TIC", "TIE", "TIM", "TIN", "TIP",
        "TO", "TOE", "TOG", "TOM", "TON", "TOO", "TOP", "TOW", "TOY", "TRY", "TUB", "TUG", "TUM",
        "TUN", "TWO", "UN", "UP", "US", "USE", "VAN", "VAT", "VET", "VIE", "WAD", "WAG", "WAR",
        "WAS", "WAY", "WE", "WEB", "WED", "WEE", "WET", "WHO", "WHY", "WIN", "WIT", "WOK", "WON",
        "WOO", "WOW", "WRY", "WU", "YAM", "YAP", "YAW", "YE", "YEA", "YES", "YET", "YOU", "ABED",
        "ABEL", "ABET", "ABLE", "ABUT", "ACHE", "ACID", "ACME", "ACRE", "ACTA", "ACTS", "ADAM",
        "ADDS", "ADEN", "AFAR", "AFRO", "AGEE", "AHEM", "AHOY", "AIDA", "AIDE", "AIDS", "AIRY",
        "AJAR", "AKIN", "ALAN", "ALEC", "ALGA", "ALIA", "ALLY", "ALMA", "ALOE", "ALSO", "ALTO",
        "ALUM", "ALVA", "AMEN", "AMES", "AMID", "AMMO", "AMOK", "AMOS", "AMRA", "ANDY", "ANEW",
        "ANNA", "ANNE", "ANTE", "ANTI", "AQUA", "ARAB", "ARCH", "AREA", "ARGO", "ARID", "ARMY",
        "ARTS", "ARTY", "ASIA", "ASKS", "ATOM", "AUNT", "AURA", "AUTO", "AVER", "AVID", "AVIS",
        "AVON", "AVOW", "AWAY", "AWRY", "BABE", "BABY", "BACH", "BACK", "BADE", "BAIL", "BAIT",
        "BAKE", "BALD", "BALE", "BALI", "BALK", "BALL", "BALM", "BAND", "BANE", "BANG", "BANK",
        "BARB", "BARD", "BARE", "BARK", "BARN", "BARR", "BASE", "BASH", "BASK", "BASS", "BATE",
        "BATH", "BAWD", "BAWL", "BEAD", "BEAK", "BEAM", "BEAN", "BEAR", "BEAT", "BEAU", "BECK",
        "BEEF", "BEEN", "BEER", "BEET", "BELA", "BELL", "BELT", "BEND", "BENT", "BERG", "BERN",
        "BERT", "BESS", "BEST", "BETA", "BETH", "BHOY", "BIAS", "BIDE", "BIEN", "BILE", "BILK",
        "BILL", "BIND", "BING", "BIRD", "BITE", "BITS", "BLAB", "BLAT", "BLED", "BLEW", "BLOB",
        "BLOC", "BLOT", "BLOW", "BLUE", "BLUM", "BLUR", "BOAR", "BOAT", "BOCA", "BOCK", "BODE",
        "BODY", "BOGY", "BOHR", "BOIL", "BOLD", "BOLO", "BOLT", "BOMB", "BONA", "BOND", "BONE",
        "BONG", "BONN", "BONY", "BOOK", "BOOM", "BOON", "BOOT", "BORE", "BORG", "BORN", "BOSE",
        "BOSS", "BOTH", "BOUT", "BOWL", "BOYD", "BRAD", "BRAE", "BRAG", "BRAN", "BRAY", "BRED",
        "BREW", "BRIG", "BRIM", "BROW", "BUCK", "BUDD", "BUFF", "BULB", "BULK", "BULL", "BUNK",
        "BUNT", "BUOY", "BURG", "BURL", "BURN", "BURR", "BURT", "BURY", "BUSH", "BUSS", "BUST",
        "BUSY", "BYTE", "CADY", "CAFE", "CAGE", "CAIN", "CAKE", "CALF", "CALL", "CALM", "CAME",
        "CANE", "CANT", "CARD", "CARE", "CARL", "CARR", "CART", "CASE", "CASH", "CASK", "CAST",
        "CAVE", "CEIL", "CELL", "CENT", "CERN", "CHAD", "CHAR", "CHAT", "CHAW", "CHEF", "CHEN",
        "CHEW", "CHIC", "CHIN", "CHOU", "CHOW", "CHUB", "CHUG", "CHUM", "CITE", "CITY", "CLAD",
        "CLAM", "CLAN", "CLAW", "CLAY", "CLOD", "CLOG", "CLOT", "CLUB", "CLUE", "COAL", "COAT",
        "COCA", "COCK", "COCO", "CODA", "CODE", "CODY", "COED", "COIL", "COIN", "COKE", "COLA",
        "COLD", "COLT", "COMA", "COMB", "COME", "COOK", "COOL", "COON", "COOT", "CORD", "CORE",
        "CORK", "CORN", "COST", "COVE", "COWL", "CRAB", "CRAG", "CRAM", "CRAY", "CREW", "CRIB",
        "CROW", "CRUD", "CUBA", "CUBE", "CUFF", "CULL", "CULT", "CUNY", "CURB", "CURD", "CURE",
        "CURL", "CURT", "CUTS", "DADE", "DALE", "DAME", "DANA", "DANE", "DANG", "DANK", "DARE",
        "DARK", "DARN", "DART", "DASH", "DATA", "DATE", "DAVE", "DAVY", "DAWN", "DAYS", "DEAD",
        "DEAF", "DEAL", "DEAN", "DEAR", "DEBT", "DECK", "DEED", "DEEM", "DEER", "DEFT", "DEFY",
        "DELL", "DENT", "DENY", "DESK", "DIAL", "DICE", "DIED", "DIET", "DIME", "DINE", "DING",
        "DINT", "DIRE", "DIRT", "DISC", "DISH", "DISK", "DIVE", "DOCK", "DOES", "DOLE", "DOLL",
        "DOLT", "DOME", "DONE", "DOOM", "DOOR", "DORA", "DOSE", "DOTE", "DOUG", "DOUR", "DOVE",
        "DOWN", "DRAB", "DRAG", "DRAM", "DRAW", "DREW", "DRUB", "DRUG", "DRUM", "DUAL", "DUCK",
        "DUCT", "DUEL", "DUET", "DUKE", "DULL", "DUMB", "DUNE", "DUNK", "DUSK", "DUST", "DUTY",
        "EACH", "EARL", "EARN", "EASE", "EAST", "EASY", "EBEN", "ECHO", "EDDY", "EDEN", "EDGE",
        "EDGY", "EDIT", "EDNA", "EGAN", "ELAN", "ELBA", "ELLA", "ELSE", "EMIL", "EMIT", "EMMA",
        "ENDS", "ERIC", "EROS", "EVEN", "EVER", "EVIL", "EYED", "FACE", "FACT", "FADE", "FAIL",
        "FAIN", "FAIR", "FAKE", "FALL", "FAME", "FANG", "FARM", "FAST", "FATE", "FAWN", "FEAR",
        "FEAT", "FEED", "FEEL", "FEET", "FELL", "FELT", "FEND", "FERN", "FEST", "FEUD", "FIEF",
        "FIGS", "FILE", "FILL", "FILM", "FIND", "FINE", "FINK", "FIRE", "FIRM", "FISH", "FISK",
        "FIST", "FITS", "FIVE", "FLAG", "FLAK", "FLAM", "FLAT", "FLAW", "FLEA", "FLED", "FLEW",
        "FLIT", "FLOC", "FLOG", "FLOW", "FLUB", "FLUE", "FOAL", "FOAM", "FOGY", "FOIL", "FOLD",
        "FOLK", "FOND", "FONT", "FOOD", "FOOL", "FOOT", "FORD", "FORE", "FORK", "FORM", "FORT",
        "FOSS", "FOUL", "FOUR", "FOWL", "FRAU", "FRAY", "FRED", "FREE", "FRET", "FREY", "FROG",
        "FROM", "FUEL", "FULL", "FUME", "FUND", "FUNK", "FURY", "FUSE", "FUSS", "GAFF", "GAGE",
        "GAIL", "GAIN", "GAIT", "GALA", "GALE", "GALL", "GALT", "GAME", "GANG", "GARB", "GARY",
        "GASH", "GATE", "GAUL", "GAUR", "GAVE", "GAWK", "GEAR", "GELD", "GENE", "GENT", "GERM",
        "GETS", "GIBE", "GIFT", "GILD", "GILL", "GILT", "GINA", "GIRD", "GIRL", "GIST", "GIVE",
        "GLAD", "GLEE", "GLEN", "GLIB", "GLOB", "GLOM", "GLOW", "GLUE", "GLUM", "GLUT", "GOAD",
        "GOAL", "GOAT", "GOER", "GOES", "GOLD", "GOLF", "GONE", "GONG", "GOOD", "GOOF", "GORE",
        "GORY", "GOSH", "GOUT", "GOWN", "GRAB", "GRAD", "GRAY", "GREG", "GREW", "GREY", "GRID",
        "GRIM", "GRIN", "GRIT", "GROW", "GRUB", "GULF", "GULL", "GUNK", "GURU", "GUSH", "GUST",
        "GWEN", "GWYN", "HAAG", "HAAS", "HACK", "HAIL", "HAIR", "HALE", "HALF", "HALL", "HALO",
        "HALT", "HAND", "HANG", "HANK", "HANS", "HARD", "HARK", "HARM", "HART", "HASH", "HAST",
        "HATE", "HATH", "HAUL", "HAVE", "HAWK", "HAYS", "HEAD", "HEAL", "HEAR", "HEAT", "HEBE",
        "HECK", "HEED", "HEEL", "HEFT", "HELD", "HELL", "HELM", "HERB", "HERD", "HERE", "HERO",
        "HERS", "HESS", "HEWN", "HICK", "HIDE", "HIGH", "HIKE", "HILL", "HILT", "HIND", "HINT",
        "HIRE", "HISS", "HIVE", "HOBO", "HOCK", "HOFF", "HOLD", "HOLE", "HOLM", "HOLT", "HOME",
        "HONE", "HONK", "HOOD", "HOOF", "HOOK", "HOOT", "HORN", "HOSE", "HOST", "HOUR", "HOVE",
        "HOWE", "HOWL", "HOYT", "HUCK", "HUED", "HUFF", "HUGE", "HUGH", "HUGO", "HULK", "HULL",
        "HUNK", "HUNT", "HURD", "HURL", "HURT", "HUSH", "HYDE", "HYMN", "IBIS", "ICON", "IDEA",
        "IDLE", "IFFY", "INCA", "INCH", "INTO", "IONS", "IOTA", "IOWA", "IRIS", "IRMA", "IRON",
        "ISLE", "ITCH", "ITEM", "IVAN", "JACK", "JADE", "JAIL", "JAKE", "JANE", "JAVA", "JEAN",
        "JEFF", "JERK", "JESS", "JEST", "JIBE", "JILL", "JILT", "JIVE", "JOAN", "JOBS", "JOCK",
        "JOEL", "JOEY", "JOHN", "JOIN", "JOKE", "JOLT", "JOVE", "JUDD", "JUDE", "JUDO", "JUDY",
        "JUJU", "JUKE", "JULY", "JUNE", "JUNK", "JUNO", "JURY", "JUST", "JUTE", "KAHN", "KALE",
        "KANE", "KANT", "KARL", "KATE", "KEEL", "KEEN", "KENO", "KENT", "KERN", "KERR", "KEYS",
        "KICK", "KILL", "KIND", "KING", "KIRK", "KISS", "KITE", "KLAN", "KNEE", "KNEW", "KNIT",
        "KNOB", "KNOT", "KNOW", "KOCH", "KONG", "KUDO", "KURD", "KURT", "KYLE", "LACE", "LACK",
        "LACY", "LADY", "LAID", "LAIN", "LAIR", "LAKE", "LAMB", "LAME", "LAND", "LANE", "LANG",
        "LARD", "LARK", "LASS", "LAST", "LATE", "LAUD", "LAVA", "LAWN", "LAWS", "LAYS", "LEAD",
        "LEAF", "LEAK", "LEAN", "LEAR", "LEEK", "LEER", "LEFT", "LEND", "LENS", "LENT", "LEON",
        "LESK", "LESS", "LEST", "LETS", "LIAR", "LICE", "LICK", "LIED", "LIEN", "LIES", "LIEU",
        "LIFE", "LIFT", "LIKE", "LILA", "LILT", "LILY", "LIMA", "LIMB", "LIME", "LIND", "LINE",
        "LINK", "LINT", "LION", "LISA", "LIST", "LIVE", "LOAD", "LOAF", "LOAM", "LOAN", "LOCK",
        "LOFT", "LOGE", "LOIS", "LOLA", "LONE", "LONG", "LOOK", "LOON", "LOOT", "LORD", "LORE",
        "LOSE", "LOSS", "LOST", "LOUD", "LOVE", "LOWE", "LUCK", "LUCY", "LUGE", "LUKE", "LULU",
        "LUND", "LUNG", "LURA", "LURE", "LURK", "LUSH", "LUST", "LYLE", "LYNN", "LYON", "LYRA",
        "MACE", "MADE", "MAGI", "MAID", "MAIL", "MAIN", "MAKE", "MALE", "MALI", "MALL", "MALT",
        "MANA", "MANN", "MANY", "MARC", "MARE", "MARK", "MARS", "MART", "MARY", "MASH", "MASK",
        "MASS", "MAST", "MATE", "MATH", "MAUL", "MAYO", "MEAD", "MEAL", "MEAN", "MEAT", "MEEK",
        "MEET", "MELD", "MELT", "MEMO", "MEND", "MENU", "MERT", "MESH", "MESS", "MICE", "MIKE",
        "MILD", "MILE", "MILK", "MILL", "MILT", "MIMI", "MIND", "MINE", "MINI", "MINK", "MINT",
        "MIRE", "MISS", "MIST", "MITE", "MITT", "MOAN", "MOAT", "MOCK", "MODE", "MOLD", "MOLE",
        "MOLL", "MOLT", "MONA", "MONK", "MONT", "MOOD", "MOON", "MOOR", "MOOT", "MORE", "MORN",
        "MORT", "MOSS", "MOST", "MOTH", "MOVE", "MUCH", "MUCK", "MUDD", "MUFF", "MULE", "MULL",
        "MURK", "MUSH", "MUST", "MUTE", "MUTT", "MYRA", "MYTH", "NAGY", "NAIL", "NAIR", "NAME",
        "NARY", "NASH", "NAVE", "NAVY", "NEAL", "NEAR", "NEAT", "NECK", "NEED", "NEIL", "NELL",
        "NEON", "NERO", "NESS", "NEST", "NEWS", "NEWT", "NIBS", "NICE", "NICK", "NILE", "NINA",
        "NINE", "NOAH", "NODE", "NOEL", "NOLL", "NONE", "NOOK", "NOON", "NORM", "NOSE", "NOTE",
        "NOUN", "NOVA", "NUDE", "NULL", "NUMB", "OATH", "OBEY", "OBOE", "ODIN", "OHIO", "OILY",
        "OINT", "OKAY", "OLAF", "OLDY", "OLGA", "OLIN", "OMAN", "OMEN", "OMIT", "ONCE", "ONES",
        "ONLY", "ONTO", "ONUS", "ORAL", "ORGY", "OSLO", "OTIS", "OTTO", "OUCH", "OUST", "OUTS",
        "OVAL", "OVEN", "OVER", "OWLY", "OWNS", "QUAD", "QUIT", "QUOD", "RACE", "RACK", "RACY",
        "RAFT", "RAGE", "RAID", "RAIL", "RAIN", "RAKE", "RANK", "RANT", "RARE", "RASH", "RATE",
        "RAVE", "RAYS", "READ", "REAL", "REAM", "REAR", "RECK", "REED", "REEF", "REEK", "REEL",
        "REID", "REIN", "RENA", "REND", "RENT", "REST", "RICE", "RICH", "RICK", "RIDE", "RIFT",
        "RILL", "RIME", "RING", "RINK", "RISE", "RISK", "RITE", "ROAD", "ROAM", "ROAR", "ROBE",
        "ROCK", "RODE", "ROIL", "ROLL", "ROME", "ROOD", "ROOF", "ROOK", "ROOM", "ROOT", "ROSA",
        "ROSE", "ROSS", "ROSY", "ROTH", "ROUT", "ROVE", "ROWE", "ROWS", "RUBE", "RUBY", "RUDE",
        "RUDY", "RUIN", "RULE", "RUNG", "RUNS", "RUNT", "RUSE", "RUSH", "RUSK", "RUSS", "RUST",
        "RUTH", "SACK", "SAFE", "SAGE", "SAID", "SAIL", "SALE", "SALK", "SALT", "SAME", "SAND",
        "SANE", "SANG", "SANK", "SARA", "SAUL", "SAVE", "SAYS", "SCAN", "SCAR", "SCAT", "SCOT",
        "SEAL", "SEAM", "SEAR", "SEAT", "SEED", "SEEK", "SEEM", "SEEN", "SEES", "SELF", "SELL",
        "SEND", "SENT", "SETS", "SEWN", "SHAG", "SHAM", "SHAW", "SHAY", "SHED", "SHIM", "SHIN",
        "SHOD", "SHOE", "SHOT", "SHOW", "SHUN", "SHUT", "SICK", "SIDE", "SIFT", "SIGH", "SIGN",
        "SILK", "SILL", "SILO", "SILT", "SINE", "SING", "SINK", "SIRE", "SITE", "SITS", "SITU",
        "SKAT", "SKEW", "SKID", "SKIM", "SKIN", "SKIT", "SLAB", "SLAM", "SLAT", "SLAY", "SLED",
        "SLEW", "SLID", "SLIM", "SLIT", "SLOB", "SLOG", "SLOT", "SLOW", "SLUG", "SLUM", "SLUR",
        "SMOG", "SMUG", "SNAG", "SNOB", "SNOW", "SNUB", "SNUG", "SOAK", "SOAR", "SOCK", "SODA",
        "SOFA", "SOFT", "SOIL", "SOLD", "SOME", "SONG", "SOON", "SOOT", "SORE", "SORT", "SOUL",
        "SOUR", "SOWN", "STAB", "STAG", "STAN", "STAR", "STAY", "STEM", "STEW", "STIR", "STOW",
        "STUB", "STUN", "SUCH", "SUDS", "SUIT", "SULK", "SUMS", "SUNG", "SUNK", "SURE", "SURF",
        "SWAB", "SWAG", "SWAM", "SWAN", "SWAT", "SWAY", "SWIM", "SWUM", "TACK", "TACT", "TAIL",
        "TAKE", "TALE", "TALK", "TALL", "TANK", "TASK", "TATE", "TAUT", "TEAL", "TEAM", "TEAR",
        "TECH", "TEEM", "TEEN", "TEET", "TELL", "TEND", "TENT", "TERM", "TERN", "TESS", "TEST",
        "THAN", "THAT", "THEE", "THEM", "THEN", "THEY", "THIN", "THIS", "THUD", "THUG", "TICK",
        "TIDE", "TIDY", "TIED", "TIER", "TILE", "TILL", "TILT", "TIME", "TINA", "TINE", "TINT",
        "TINY", "TIRE", "TOAD", "TOGO", "TOIL", "TOLD", "TOLL", "TONE", "TONG", "TONY", "TOOK",
        "TOOL", "TOOT", "TORE", "TORN", "TOTE", "TOUR", "TOUT", "TOWN", "TRAG", "TRAM", "TRAY",
        "TREE", "TREK", "TRIG", "TRIM", "TRIO", "TROD", "TROT", "TROY", "TRUE", "TUBA", "TUBE",
        "TUCK", "TUFT", "TUNA", "TUNE", "TUNG", "TURF", "TURN", "TUSK", "TWIG", "TWIN", "TWIT",
        "ULAN", "UNIT", "URGE", "USED", "USER", "USES", "UTAH", "VAIL", "VAIN", "VALE", "VARY",
        "VASE", "VAST", "VEAL", "VEDA", "VEIL", "VEIN", "VEND", "VENT", "VERB", "VERY", "VETO",
        "VICE", "VIEW", "VINE", "VISE", "VOID", "VOLT", "VOTE", "WACK", "WADE", "WAGE", "WAIL",
        "WAIT", "WAKE", "WALE", "WALK", "WALL", "WALT", "WAND", "WANE", "WANG", "WANT", "WARD",
        "WARM", "WARN", "WART", "WASH", "WAST", "WATS", "WATT", "WAVE", "WAVY", "WAYS", "WEAK",
        "WEAL", "WEAN", "WEAR", "WEED", "WEEK", "WEIR", "WELD", "WELL", "WELT", "WENT", "WERE",
        "WERT", "WEST", "WHAM", "WHAT", "WHEE", "WHEN", "WHET", "WHOA", "WHOM", "WICK", "WIFE",
        "WILD", "WILL", "WIND", "WINE", "WING", "WINK", "WINO", "WIRE", "WISE", "WISH", "WITH",
        "WOLF", "WONT", "WOOD", "WOOL", "WORD", "WORE", "WORK", "WORM", "WORN", "WOVE", "WRIT",
        "WYNN", "YALE", "YANG", "YANK", "YARD", "YARN", "YAWL", "YAWN", "YEAH", "YEAR", "YELL",
        "YOGA", "YOKE",
    ];

    /// Extracts `length` bits (<=11) starting at bit `start` from `s`, matching rippled's
    /// `RFC1751::extract` exactly (24-bit window, right-justify, trim).
    fn extract(s: &[u8], start: usize, length: usize) -> u32 {
        let shift_r: i32 = 24 - (length as i32 + (start % 8) as i32);
        let cl = s[start / 8] as u32;
        let cc = if shift_r < 16 {
            s[start / 8 + 1] as u32
        } else {
            0
        };
        let cr = if shift_r < 8 {
            s[start / 8 + 2] as u32
        } else {
            0
        };
        let mut x = (cl << 8 | cc) << 8 | cr;
        x >>= shift_r as u32;
        x & (0xffffu32 >> (16 - length))
    }

    /// Encodes 8 bytes as six English words (rippled's `btoe`): append 2 parity bits, then
    /// take six 11-bit groups as dictionary indices.
    fn btoe(data: &[u8]) -> String {
        let mut buf = [0u8; 9];
        buf[..8].copy_from_slice(&data[..8]);
        let mut p: u32 = 0;
        let mut i = 0;
        while i < 64 {
            p += extract(&buf, i, 2);
            i += 2;
        }
        buf[8] = (p as u8) << 6;
        let w = |start| RFC1751_DICT[extract(&buf, start, 11) as usize];
        format!("{} {} {} {} {} {}", w(0), w(11), w(22), w(33), w(44), w(55))
    }

    /// Encodes a 16-byte key as twelve English words (rippled's `getEnglishFromKey`).
    /// rippled feeds the master seed to RFC-1751 in reversed byte order, so match that.
    pub(super) fn english_from_key(key: &[u8]) -> String {
        let mut k = key.to_vec();
        k.reverse();
        format!("{} {}", btoe(&k[0..8]), btoe(&k[8..16]))
    }
}
