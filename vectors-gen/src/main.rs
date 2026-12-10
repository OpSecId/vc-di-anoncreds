//! Test vector generator and checker for the `anoncreds-2023` Data Integrity
//! cryptosuite specification.
//!
//! Usage:
//!   vc-di-anoncreds-vectors generate <TestVectors dir>
//!   vc-di-anoncreds-vectors verify   <TestVectors dir>
//!   vc-di-anoncreds-vectors generate-vpr <TestVectors dir>
//!
//! `generate` runs every scenario with anoncreds-rs and writes each
//! intermediate value. CL signatures and proofs are randomized, so a new run
//! produces different bytes; every run is self-consistent.
//!
//! `generate-vpr` writes only `vprPresentation/`, from the keys and
//! credentials already in the directory, so the other vectors do not change.
//!
//! `verify` reads the committed vectors back and checks that each presentation
//! gives the recorded verification result, that each proofValue decodes to the
//! recorded structure, and that the attribute encodings match.

use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

use anoncreds::data_types::cred_def::{CredentialDefinition, CredentialDefinitionId};
use anoncreds::data_types::issuer_id::IssuerId;
use anoncreds::data_types::rev_reg_def::RevocationRegistryDefinitionId;
use anoncreds::data_types::schema::{Schema, SchemaId};
use anoncreds::data_types::w3c::VerifiableCredentialSpecVersion;
use anoncreds::data_types::w3c::credential::W3CCredential;
use anoncreds::data_types::w3c::presentation::W3CPresentation;
use anoncreds::data_types::w3c::proof::DataIntegrityProofValue;
use anoncreds::tails::TailsFileWriter;
use anoncreds::types::{
    CredentialDefinitionConfig, CredentialDefinitionPrivate, CredentialRevocationConfig,
    LinkSecret, MakeCredentialValues, PresentCredentials, PresentationRequest,
    RegistryType, RevocationRegistryDefinition, RevocationStatusList, SignatureType,
};
use anoncreds::w3c::types::MakeCredentialAttributes;
use anoncreds::{issuer, prover, verifier, w3c};
use base64::Engine;
use serde::Serialize;
use serde_json::{Value, json};

const V2: Option<VerifiableCredentialSpecVersion> = Some(VerifiableCredentialSpecVersion::V2_0);

// Identifiers used throughout the vectors.
const UNI_ISSUER: &str = "did:example:university";
const DEGREE_SCHEMA_ID: &str = "did:example:university/anoncreds/v0/SCHEMA/degree/1.0";
const DEGREE_CRED_DEF_ID: &str = "did:example:university/anoncreds/v0/CLAIM_DEF/degree/default";
const DEGREE_REV_CRED_DEF_ID: &str =
    "did:example:university/anoncreds/v0/CLAIM_DEF/degree/revocable";
const DEGREE_REV_REG_ID: &str =
    "did:example:university/anoncreds/v0/REV_REG_DEF/degree/revocable/registry-1";
const EMP_ISSUER: &str = "did:example:employer";
const BADGE_SCHEMA_ID: &str = "did:example:employer/anoncreds/v0/SCHEMA/badge/1.0";
const BADGE_CRED_DEF_ID: &str = "did:example:employer/anoncreds/v0/CLAIM_DEF/badge/default";

const DEGREE_ATTRS: &[&str] = &["name", "degree", "major", "year", "age"];
const BADGE_ATTRS: &[&str] = &["name", "role", "department"];

const REV_IDX: u32 = 3;
const REV_MAX: u32 = 8;
// 2026-01-01T00:00:00Z and later points on the revocation timeline.
const T_LIST_CREATED: u64 = 1_767_225_600;
const T_ISSUED: u64 = T_LIST_CREATED + 60;
const T_REVOKED: u64 = T_LIST_CREATED + 3_600;
// When the verifier and the holder each derive the presentation request in
// vprPresentation. The holder does not know the verifier's time.
const T_VERIFIER_REQUEST: u64 = T_LIST_CREATED + 600;
const T_HOLDER_REQUEST: u64 = T_LIST_CREATED + 900;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 {
        eprintln!("usage: {} (generate|generate-vpr|verify) <TestVectors dir>", args[0]);
        std::process::exit(2);
    }
    let dir = PathBuf::from(&args[2]);
    match args[1].as_str() {
        "generate" => generate(&dir),
        "generate-vpr" => generate_vpr(&dir),
        "verify" => {
            let failures = check(&dir);
            if failures > 0 {
                eprintln!("{failures} check(s) failed");
                std::process::exit(1);
            }
            println!("all checks passed");
        }
        other => {
            eprintln!("unknown mode {other}");
            std::process::exit(2);
        }
    }
}

// ---------------------------------------------------------------- helpers

const UNDEFINED_TERMS_CONTEXT: &str = "https://www.w3.org/ns/credentials/undefined-terms/v2";
const ISSUER_DEPENDENT_VOCAB: &str = "https://www.w3.org/ns/credentials/issuer-dependent#";

/// Replaces, in every `@context` array, the inline issuer-dependent `@vocab`
/// object that anoncreds-rs emits with the VCDM 2.0 undefined-terms context
/// URL (`to_url` true), or the reverse (`to_url` false). `@context` is not
/// covered by the proof, so this does not affect any signature or proof.
fn swap_context(v: &mut Value, to_url: bool) {
    match v {
        Value::Object(m) => {
            for (k, val) in m.iter_mut() {
                if k == "@context" {
                    if let Value::Array(items) = val {
                        for item in items.iter_mut() {
                            let is_vocab = item == &json!({ "@vocab": ISSUER_DEPENDENT_VOCAB });
                            let is_url = item == &json!(UNDEFINED_TERMS_CONTEXT);
                            if to_url && is_vocab {
                                *item = json!(UNDEFINED_TERMS_CONTEXT);
                            } else if !to_url && is_url {
                                *item = json!({ "@vocab": ISSUER_DEPENDENT_VOCAB });
                            }
                        }
                    }
                } else {
                    swap_context(val, to_url);
                }
            }
        }
        Value::Array(items) => items.iter_mut().for_each(|x| swap_context(x, to_url)),
        _ => {}
    }
}

/// A presentation proof has no `verificationMethod` in the spec. anoncreds-rs
/// writes the `cred_def_id` of the last credential there and requires it when
/// parsing. With `to_spec` true this removes it from a presentation's proof;
/// with `to_spec` false it puts the anoncreds-rs value back. The property is
/// not covered by the proof.
fn swap_presentation_vm(v: &mut Value, to_spec: bool) {
    if v.get("verifiableCredential").is_none() || !v["proof"].is_object() {
        return;
    }
    if to_spec {
        v["proof"].as_object_mut().unwrap().remove("verificationMethod");
    } else if v["proof"].get("verificationMethod").is_none() {
        let last = v["verifiableCredential"]
            .as_array()
            .and_then(|vcs| vcs.last())
            .map(|vc| first_proof(vc)["verificationMethod"].clone());
        if let Some(vm) = last {
            v["proof"]["verificationMethod"] = vm;
        }
    }
}

/// Writes a value as pretty JSON, in the spec's form (undefined-terms context,
/// no presentation proof verificationMethod).
fn write_json<T: Serialize + ?Sized>(dir: &Path, name: &str, value: &T) -> Value {
    let mut v = serde_json::to_value(value).expect("serialize");
    swap_context(&mut v, true);
    swap_presentation_vm(&mut v, true);
    fs::create_dir_all(dir).unwrap();
    let mut s = serde_json::to_string_pretty(&v).unwrap();
    s.push('\n');
    fs::write(dir.join(name), s).unwrap();
    v
}

fn read_json(path: &Path) -> Value {
    serde_json::from_str(&fs::read_to_string(path).unwrap_or_else(|e| panic!("{path:?}: {e}")))
        .unwrap_or_else(|e| panic!("{path:?}: {e}"))
}

fn from_json<T: serde::de::DeserializeOwned>(v: &Value) -> T {
    serde_json::from_value(v.clone()).expect("deserialize")
}

/// Strips the multibase `u` header and base64url-no-pad decodes.
fn proof_value_bytes(proof_value: &str) -> Vec<u8> {
    let rest = proof_value.strip_prefix('u').expect("proofValue must start with u");
    base64::engine::general_purpose::URL_SAFE_NO_PAD
        .decode(rest)
        .expect("base64url")
}

/// Converts a MessagePack value to JSON for display. Byte arrays (arrays of
/// at least 8 unsigned 8-bit integers, which is how CL big numbers are
/// serialized) are rendered as a hex string with a `0x` prefix.
fn msgpack_to_json(v: &rmpv::Value) -> Value {
    use rmpv::Value as M;
    match v {
        M::Nil => Value::Null,
        M::Boolean(b) => json!(b),
        M::Integer(i) => {
            if let Some(u) = i.as_u64() {
                json!(u)
            } else {
                json!(i.as_i64().unwrap())
            }
        }
        M::F32(f) => json!(f),
        M::F64(f) => json!(f),
        M::String(s) => json!(s.as_str().unwrap_or("<invalid utf8>")),
        M::Binary(b) => json!(format!("bin:0x{}", hex::encode(b))),
        M::Array(items) => {
            let bytes: Option<Vec<u8>> = items
                .iter()
                .map(|x| x.as_u64().filter(|n| *n <= 255).map(|n| n as u8))
                .collect();
            match bytes {
                Some(b) if b.len() >= 8 => json!(format!("0x{}", hex::encode(b))),
                _ => Value::Array(items.iter().map(msgpack_to_json).collect()),
            }
        }
        M::Map(entries) => {
            let mut m = serde_json::Map::new();
            for (k, val) in entries {
                let key = match k {
                    M::String(s) => s.as_str().unwrap_or("").to_string(),
                    other => other.to_string(),
                };
                m.insert(key, msgpack_to_json(val));
            }
            Value::Object(m)
        }
        M::Ext(t, b) => json!({ "ext": t, "data": hex::encode(b) }),
    }
}

/// Decodes a proofValue two ways: the MessagePack wire structure, and the
/// semantic structure (big numbers as decimal strings) produced by
/// anoncreds-rs itself.
fn decode_proof_value(proof_value: &str) -> (Value, Value) {
    let bytes = proof_value_bytes(proof_value);
    let wire = rmpv::decode::read_value(&mut bytes.as_slice()).expect("msgpack");
    let semantic: DataIntegrityProofValue = rmp_serde::from_slice(&bytes).expect("proof value");
    (
        msgpack_to_json(&wire),
        serde_json::to_value(&semantic).unwrap(),
    )
}

fn first_proof(doc: &Value) -> &Value {
    match &doc["proof"] {
        Value::Array(a) => &a[0],
        p => p,
    }
}

/// Writes `<prefix>ProofValueWire.json` and `<prefix>ProofValueDecoded.json`
/// for the first proof of `doc`.
fn write_decoded(dir: &Path, prefix: &str, proof: &Value) {
    let pv = proof["proofValue"].as_str().unwrap();
    let (wire, semantic) = decode_proof_value(pv);
    write_json(dir, &format!("{prefix}ProofValueWire.json"), &wire);
    write_json(dir, &format!("{prefix}ProofValueDecoded.json"), &semantic);
}

/// The proof options of a proof: every property except `proofValue`.
fn proof_options(proof: &Value) -> Value {
    let mut p = proof.clone();
    p.as_object_mut().unwrap().remove("proofValue");
    p
}

fn encoded_attributes(subject: &Value) -> Value {
    let mut out = serde_json::Map::new();
    for (name, value) in subject.as_object().unwrap() {
        let raw = match value {
            Value::String(s) => s.clone(),
            other => other.to_string(),
        };
        out.insert(
            name.clone(),
            json!({ "raw": raw, "encoded": encode(&raw) }),
        );
    }
    Value::Object(out)
}

fn encode(raw: &str) -> String {
    let mut v = MakeCredentialValues::default();
    v.add_raw("a", raw).expect("encode");
    let values: anoncreds::types::CredentialValues = v.into();
    values.0["a"].encoded.clone()
}

/// Verifies a W3C presentation given as JSON. Returns `true`, `false`, or
/// `error: <message>` for a presentation that fails to parse or raises an
/// error during verification.
#[allow(clippy::too_many_arguments)]
fn verify_vp(
    vp: &Value,
    pres_req: &PresentationRequest,
    schemas: &HashMap<SchemaId, Schema>,
    cred_defs: &HashMap<CredentialDefinitionId, CredentialDefinition>,
    rev_reg_defs: Option<&HashMap<RevocationRegistryDefinitionId, RevocationRegistryDefinition>>,
    rev_lists: Option<Vec<RevocationStatusList>>,
) -> String {
    // anoncreds-rs requires its inline @vocab object in the presentation's
    // @context and rejects the undefined-terms URL, so convert back first.
    let mut vp = vp.clone();
    swap_context(&mut vp, false);
    swap_presentation_vm(&mut vp, false);
    let presentation: W3CPresentation = match serde_json::from_value(vp) {
        Ok(p) => p,
        Err(e) => return format!("error: {e}"),
    };
    match w3c::verifier::verify_presentation(
        &presentation,
        pres_req,
        schemas,
        cred_defs,
        rev_reg_defs,
        rev_lists,
        None,
    ) {
        Ok(true) => "true".into(),
        Ok(false) => "false".into(),
        Err(e) => format!("error: {e}"),
    }
}

// ---------------------------------------------------------------- generate

struct Issuer {
    schema: Schema,
    schema_id: SchemaId,
    cred_def: CredentialDefinition,
    cred_def_priv: CredentialDefinitionPrivate,
    cred_def_id: CredentialDefinitionId,
    kcp: anoncreds::types::CredentialKeyCorrectnessProof,
}

fn make_issuer(
    keys: &Path,
    label: &str,
    issuer_id: &str,
    schema_name: &str,
    attrs: &[&str],
    schema_id: &str,
    cred_def_id: &str,
    tag: &str,
    revocable: bool,
    schema: Option<Schema>,
) -> Issuer {
    let issuer_id = IssuerId::new(issuer_id).unwrap();
    let schema = schema.unwrap_or_else(|| {
        issuer::create_schema(schema_name, "1.0", issuer_id.clone(), attrs.into()).unwrap()
    });
    let schema_id = SchemaId::new(schema_id).unwrap();
    let (cred_def, cred_def_priv, kcp) = issuer::create_credential_definition(
        schema_id.clone(),
        &schema,
        issuer_id,
        tag,
        SignatureType::CL,
        CredentialDefinitionConfig { support_revocation: revocable },
    )
    .unwrap();
    write_json(keys, &format!("{label}Schema.json"), &schema);
    write_json(keys, &format!("{label}CredDef.json"), &cred_def);
    write_json(keys, &format!("{label}CredDefPrivate.json"), &cred_def_priv);
    write_json(keys, &format!("{label}KeyCorrectnessProof.json"), &kcp);
    Issuer {
        schema,
        schema_id,
        cred_def,
        cred_def_priv,
        cred_def_id: CredentialDefinitionId::new(cred_def_id).unwrap(),
        kcp,
    }
}

/// Issues a credential and has the holder process it, writing every step to
/// `dir`. Returns the processed credential.
fn issue(
    dir: &Path,
    iss: &Issuer,
    link_secret: &LinkSecret,
    attrs: &[(&str, &str)],
    rev: Option<CredentialRevocationConfig>,
    rev_reg_def: Option<&RevocationRegistryDefinition>,
) -> W3CCredential {
    let offer =
        issuer::create_credential_offer(iss.schema_id.clone(), iss.cred_def_id.clone(), &iss.kcp)
            .unwrap();
    write_json(dir, "credentialOffer.json", &offer);
    let (req, req_meta) = prover::create_credential_request(
        Some("test-vector-entropy"),
        None,
        &iss.cred_def,
        link_secret,
        "link-secret-1",
        &offer,
    )
    .unwrap();
    write_json(dir, "credentialRequest.json", &req);
    write_json(dir, "credentialRequestMetadata.json", &req_meta);

    let mut subject = MakeCredentialAttributes::default();
    let mut input = serde_json::Map::new();
    for (k, v) in attrs {
        subject.add(*k, *v);
        input.insert(
            k.to_string(),
            v.parse::<i32>().map(|n| json!(n)).unwrap_or(json!(v)),
        );
    }
    write_json(dir, "credentialSubjectInput.json", &Value::Object(input.clone()));
    write_json(dir, "encodedAttributes.json", &encoded_attributes(&Value::Object(input)));

    let issued = w3c::issuer::create_credential(
        &iss.cred_def,
        &iss.cred_def_priv,
        &offer,
        &req,
        subject.into(),
        rev,
        V2,
    )
    .unwrap();
    let issued_json = write_json(dir, "issuedCredential.json", &issued);
    let proof = first_proof(&issued_json);
    write_json(dir, "issuedProofOptions.json", &proof_options(proof));
    write_decoded(dir, "issued", proof);

    let mut processed = issued.clone();
    w3c::prover::process_credential(
        &mut processed,
        &req_meta,
        link_secret,
        &iss.cred_def,
        rev_reg_def,
    )
    .unwrap();
    let processed_json = write_json(dir, "processedCredential.json", &processed);
    write_decoded(dir, "processed", first_proof(&processed_json));
    processed
}

struct Present<'a> {
    cred: &'a W3CCredential,
    revealed: &'a [&'a str],
    unrevealed: &'a [&'a str],
    predicates: &'a [&'a str],
    timestamp: Option<u64>,
    rev_state: Option<&'a anoncreds::types::CredentialRevocationState>,
}

fn present(
    dir: &Path,
    pres_req: &PresentationRequest,
    items: &[Present],
    link_secret: &LinkSecret,
    schemas: &HashMap<SchemaId, Schema>,
    cred_defs: &HashMap<CredentialDefinitionId, CredentialDefinition>,
) -> Value {
    let mut pc = PresentCredentials::default();
    let mut selection = vec![];
    for (i, it) in items.iter().enumerate() {
        let mut c = pc.add_credential(it.cred, it.timestamp, it.rev_state);
        for r in it.revealed {
            c.add_requested_attribute(*r, true);
        }
        for r in it.unrevealed {
            c.add_requested_attribute(*r, false);
        }
        for r in it.predicates {
            c.add_requested_predicate(*r);
        }
        selection.push(json!({
            "credential": i,
            "revealedReferents": it.revealed,
            "unrevealedReferents": it.unrevealed,
            "predicateReferents": it.predicates,
            "timestamp": it.timestamp,
        }));
    }
    write_json(dir, "holderSelection.json", &selection);
    let vp = w3c::prover::create_presentation(pres_req, pc, link_secret, schemas, cred_defs, V2)
        .unwrap();
    let vp_json = write_json(dir, "presentation.json", &vp);
    for (i, vc) in vp_json["verifiableCredential"].as_array().unwrap().iter().enumerate() {
        let proof = first_proof(vc);
        write_json(dir, &format!("credential{i}ProofOptions.json"), &proof_options(proof));
        write_decoded(dir, &format!("credential{i}"), proof);
    }
    write_json(dir, "presentationProofOptions.json", &proof_options(&vp_json["proof"]));
    write_decoded(dir, "presentation", &vp_json["proof"]);
    vp_json
}

fn pres_request(dir: &Path, body: Value) -> PresentationRequest {
    let mut body = body;
    let nonce = verifier::generate_nonce().unwrap();
    body["nonce"] = json!(nonce.to_string());
    let req: PresentationRequest = from_json(&body);
    write_json(dir, "presentationRequest.json", &req);
    req
}

fn generate(out: &Path) {
    if out.exists() {
        fs::remove_dir_all(out).unwrap();
    }
    let keys = out.join("keys");

    // Attribute encoding table.
    let samples = [
        "Alice Garcia", "", "28", "0028", "+28", "-5", "2147483647", "2147483648",
        "-2147483648", "-2147483649", "28.0", "true",
    ];
    let table: Vec<Value> = samples
        .iter()
        .map(|s| json!({ "raw": s, "encoded": encode(s) }))
        .collect();
    write_json(out, "attributeEncoding.json", &table);

    // Holder link secret (test only).
    let link_secret = prover::create_link_secret().unwrap();
    let ls_str: String = link_secret.try_clone().unwrap().try_into().unwrap();
    write_json(&keys, "holderLinkSecret.json", &json!({ "linkSecret": ls_str }));

    let degree = make_issuer(
        &keys, "degree", UNI_ISSUER, "Degree", DEGREE_ATTRS, DEGREE_SCHEMA_ID,
        DEGREE_CRED_DEF_ID, "default", false, None,
    );
    let degree_rev = make_issuer(
        &keys, "degreeRevocable", UNI_ISSUER, "Degree", DEGREE_ATTRS, DEGREE_SCHEMA_ID,
        DEGREE_REV_CRED_DEF_ID, "revocable", true, Some(degree.schema.clone()),
    );
    let badge = make_issuer(
        &keys, "badge", EMP_ISSUER, "EmployeeBadge", BADGE_ATTRS, BADGE_SCHEMA_ID,
        BADGE_CRED_DEF_ID, "default", false, None,
    );

    let degree_attrs: &[(&str, &str)] = &[
        ("name", "Alice Garcia"),
        ("degree", "Bachelor of Science"),
        ("major", "Computer Science"),
        ("year", "2020"),
        ("age", "28"),
    ];

    let schemas: HashMap<SchemaId, Schema> = HashMap::from([
        (degree.schema_id.clone(), degree.schema.clone()),
        (badge.schema_id.clone(), badge.schema.clone()),
    ]);
    let cred_defs: HashMap<CredentialDefinitionId, CredentialDefinition> = HashMap::from([
        (degree.cred_def_id.clone(), degree.cred_def.try_clone().unwrap()),
        (degree_rev.cred_def_id.clone(), degree_rev.cred_def.try_clone().unwrap()),
        (badge.cred_def_id.clone(), badge.cred_def.try_clone().unwrap()),
    ]);

    // ---- Base proof.
    let base = out.join("base");
    let degree_cred = issue(&base, &degree, &link_secret, degree_attrs, None, None);

    let mut results = vec![];

    // ---- Derived proof: revealed and unrevealed attributes only.
    let d = out.join("derivedReveal");
    let req = pres_request(&d, json!({
        "name": "degree-check", "version": "1.0",
        "requested_attributes": {
            "attr_name": { "name": "name", "restrictions": { "cred_def_id": DEGREE_CRED_DEF_ID } },
            "attr_degree": { "name": "degree", "restrictions": { "cred_def_id": DEGREE_CRED_DEF_ID } },
            "attr_major": { "name": "major" }
        },
        "requested_predicates": {}
    }));
    let vp = present(&d, &req, &[Present {
        cred: &degree_cred, revealed: &["attr_name", "attr_degree"], unrevealed: &["attr_major"],
        predicates: &[], timestamp: None, rev_state: None,
    }], &link_secret, &schemas, &cred_defs);
    let r = verify_vp(&vp, &req, &schemas, &cred_defs, None, None);
    write_json(&d, "verifyResult.json", &json!({ "result": r }));
    results.push(("derivedReveal", r));

    // ---- Derived proof: predicates.
    let d = out.join("derivedPredicate");
    let req = pres_request(&d, json!({
        "name": "age-check", "version": "1.0",
        "requested_attributes": {
            "attr_degree": { "name": "degree", "restrictions": { "cred_def_id": DEGREE_CRED_DEF_ID } }
        },
        "requested_predicates": {
            "pred_age": { "name": "age", "p_type": ">=", "p_value": 18,
                          "restrictions": { "cred_def_id": DEGREE_CRED_DEF_ID } },
            "pred_year": { "name": "year", "p_type": "<", "p_value": 2025 }
        }
    }));
    let vp_pred = present(&d, &req, &[Present {
        cred: &degree_cred, revealed: &["attr_degree"], unrevealed: &[],
        predicates: &["pred_age", "pred_year"], timestamp: None, rev_state: None,
    }], &link_secret, &schemas, &cred_defs);
    let r = verify_vp(&vp_pred, &req, &schemas, &cred_defs, None, None);
    write_json(&d, "verifyResult.json", &json!({ "result": r }));
    results.push(("derivedPredicate", r));
    let pred_req = req;

    // ---- Revocation.
    let d = out.join("revocation");
    fs::create_dir_all(keys.join("tails")).unwrap();
    let mut tw = TailsFileWriter::new(Some(keys.join("tails").to_string_lossy().into()));
    let rev_reg_id = RevocationRegistryDefinitionId::new(DEGREE_REV_REG_ID).unwrap();
    let (mut rev_def, rev_priv) = issuer::create_revocation_registry_def(
        &degree_rev.cred_def,
        degree_rev.cred_def_id.clone(),
        "registry-1",
        RegistryType::CL_ACCUM,
        REV_MAX,
        &mut tw,
    )
    .unwrap();
    let tails_path = rev_def.value.tails_location.clone();
    let list0 = issuer::create_revocation_status_list(
        &degree_rev.cred_def, rev_reg_id.clone(), &rev_def, &rev_priv, true, Some(T_LIST_CREATED),
    )
    .unwrap();
    let issued_cred = issue(&d, &degree_rev, &link_secret, degree_attrs,
        Some(CredentialRevocationConfig {
            reg_def: &rev_def, reg_def_private: &rev_priv, status_list: &list0, registry_idx: REV_IDX,
        }),
        Some(&rev_def),
    );
    let list1 = issuer::update_revocation_status_list(
        &degree_rev.cred_def, &rev_def, &rev_priv, &list0,
        Some(BTreeSet::from([REV_IDX])), None, Some(T_ISSUED),
    )
    .unwrap();
    let rev_state = prover::create_or_update_revocation_state(
        &tails_path, &rev_def, &list0, REV_IDX, None, None,
    )
    .unwrap();
    write_json(&d, "revocationState.json", &rev_state);
    // Record the tails file by name only; its location is a local path.
    let tails_name = Path::new(&tails_path).file_name().unwrap().to_string_lossy().to_string();
    rev_def.value.tails_location = format!("keys/tails/{tails_name}");
    write_json(&keys, "degreeRevRegDef.json", &rev_def);
    write_json(&keys, "degreeRevRegDefPrivate.json", &rev_priv);
    write_json(&d, "statusListInitial.json", &list0);
    write_json(&d, "statusListIssued.json", &list1);

    let rev_body = json!({
        "name": "degree-not-revoked", "version": "1.0",
        "requested_attributes": {
            "attr_degree": { "name": "degree", "restrictions": { "cred_def_id": DEGREE_REV_CRED_DEF_ID } }
        },
        "requested_predicates": {
            "pred_age": { "name": "age", "p_type": ">=", "p_value": 18 }
        },
        "non_revoked": { "from": T_LIST_CREATED, "to": T_REVOKED + 60 }
    });
    let req = pres_request(&d, rev_body.clone());
    let vp = present(&d, &req, &[Present {
        cred: &issued_cred, revealed: &["attr_degree"], unrevealed: &[], predicates: &["pred_age"],
        timestamp: Some(T_ISSUED), rev_state: Some(&rev_state),
    }], &link_secret, &schemas, &cred_defs);
    let rev_defs = HashMap::from([(rev_reg_id.clone(), rev_def.clone())]);
    let r = verify_vp(&vp, &req, &schemas, &cred_defs, Some(&rev_defs), Some(vec![list1.clone()]));
    write_json(&d, "verifyResult.json", &json!({ "result": r }));
    results.push(("revocation", r));

    // Issuer revokes; holder presents again with an updated witness.
    let d2 = out.join("revocationRevoked");
    let list2 = issuer::update_revocation_status_list(
        &degree_rev.cred_def, &rev_def, &rev_priv, &list1,
        None, Some(BTreeSet::from([REV_IDX])), Some(T_REVOKED),
    )
    .unwrap();
    write_json(&d2, "statusListRevoked.json", &list2);
    let rev_state2 = prover::create_or_update_revocation_state(
        &tails_path, &rev_def, &list2, REV_IDX, Some(&rev_state), Some(&list1),
    )
    .unwrap();
    write_json(&d2, "revocationState.json", &rev_state2);
    let req = pres_request(&d2, rev_body);
    let vp = present(&d2, &req, &[Present {
        cred: &issued_cred, revealed: &["attr_degree"], unrevealed: &[], predicates: &["pred_age"],
        timestamp: Some(T_REVOKED), rev_state: Some(&rev_state2),
    }], &link_secret, &schemas, &cred_defs);
    let r = verify_vp(&vp, &req, &schemas, &cred_defs, Some(&rev_defs),
        Some(vec![list1.clone(), list2.clone()]));
    write_json(&d2, "verifyResult.json", &json!({ "result": r }));
    results.push(("revocationRevoked", r));

    // ---- Two credentials from two issuers.
    let d = out.join("multiCredential");
    let badge_dir = d.join("badgeIssuance");
    let badge_cred = issue(&badge_dir, &badge, &link_secret, &[
        ("name", "Alice Garcia"), ("role", "Engineer"), ("department", "Research"),
    ], None, None);
    let req = pres_request(&d, json!({
        "name": "employment-and-degree", "version": "1.0",
        "requested_attributes": {
            "attr_degree": { "name": "degree", "restrictions": { "cred_def_id": DEGREE_CRED_DEF_ID } },
            "attr_role": { "names": ["role", "department"],
                           "restrictions": { "cred_def_id": BADGE_CRED_DEF_ID } }
        },
        "requested_predicates": {
            "pred_year": { "name": "year", "p_type": "<=", "p_value": 2022,
                           "restrictions": { "cred_def_id": DEGREE_CRED_DEF_ID } }
        }
    }));
    let vp = present(&d, &req, &[
        Present { cred: &degree_cred, revealed: &["attr_degree"], unrevealed: &[],
                  predicates: &["pred_year"], timestamp: None, rev_state: None },
        Present { cred: &badge_cred, revealed: &["attr_role"], unrevealed: &[],
                  predicates: &[], timestamp: None, rev_state: None },
    ], &link_secret, &schemas, &cred_defs);
    let r = verify_vp(&vp, &req, &schemas, &cred_defs, None, None);
    write_json(&d, "verifyResult.json", &json!({ "result": r }));
    results.push(("multiCredential", r));

    // ---- Negative and edge vectors, all derived from derivedPredicate.
    let neg = out.join("negative");
    let base_vp = &vp_pred;
    let mut cases: Vec<(&str, &str, Value, Option<Value>)> = vec![];
    // What a conforming verifier returns for each case, by name.
    let spec_expected = |name: &str| -> &str {
        match name {
            "retypedRevealedInteger" | "alteredTypeProperty" => "accept",
            _ => "reject",
        }
    };

    let mut v = base_vp.clone();
    v["verifiableCredential"][0]["credentialSubject"]["degree"] = json!("Master of Science");
    cases.push(("tamperedRevealedValue", "A revealed attribute value is changed.", v, None));

    let mut v = base_vp.clone();
    v["verifiableCredential"][0]["credentialSubject"]
        .as_object_mut().unwrap().remove("age");
    cases.push(("missingPredicateMarker", "The predicate marker (age: true) is removed from credentialSubject.", v, None));

    let mut v = base_vp.clone();
    v["verifiableCredential"][0]["proof"]["proofPurpose"] = json!("authentication");
    cases.push(("wrongCredentialProofPurpose", "The derived credential proof uses proofPurpose authentication.", v, None));

    let mut v = base_vp.clone();
    v["proof"]["proofPurpose"] = json!("assertionMethod");
    cases.push(("wrongPresentationProofPurpose", "The presentation proof uses proofPurpose assertionMethod.", v, None));

    let mut v = base_vp.clone();
    let pres_pv = v["proof"]["proofValue"].clone();
    v["verifiableCredential"][0]["proof"]["proofValue"] = pres_pv;
    cases.push(("wrongProofValueTag", "The derived credential proofValue carries tag 3 (presentation proof) instead of tag 2.", v, None));

    let mut v = base_vp.clone();
    v["verifiableCredential"][0]["proof"]["cryptosuite"] = json!("anoncreds-2024");
    cases.push(("unknownCryptosuite", "The derived credential proof names a different cryptosuite.", v, None));

    let mut v = base_vp.clone();
    v["verifiableCredential"][0]["@context"] = json!(["https://www.w3.org/ns/credentials/v2"]);
    cases.push(("missingUndefinedTermsContext", "The derived credential's @context holds only the VC v2 context, so its credentialSubject names are undefined.", v, None));

    let mut v = base_vp.clone();
    let mut pv = proof_value_bytes(v["proof"]["proofValue"].as_str().unwrap());
    let last = pv.len() - 1;
    pv[last] ^= 0x01;
    v["proof"]["proofValue"] = json!(format!(
        "u{}", base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(&pv)));
    cases.push(("corruptedPresentationProofValue", "One bit of the presentation proofValue is flipped.", v, None));

    // Same presentation checked against a request with a different nonce.
    let mut other_req = serde_json::to_value(&pred_req).unwrap();
    other_req["nonce"] = json!(verifier::generate_nonce().unwrap().to_string());
    cases.push(("wrongNonce", "The presentation is verified against a request with a different nonce.", base_vp.clone(), Some(other_req)));

    // Edge vectors: properties that the proof does not cover.
    let mut v = base_vp.clone();
    v["proof"]["challenge"] = json!("12345");
    cases.push(("alteredChallengeProperty", "The presentation proof's challenge property is changed. The CL proof binds the request nonce, not this property, so the verifier has to compare the two.", v, None));

    let mut v = base_vp.clone();
    v["verifiableCredential"][0]["issuer"] = json!("did:example:someone-else");
    cases.push(("alteredIssuerProperty", "The derived credential's issuer property is changed. The issuer is not signed; the verifier compares it with the credential definition's issuerId.", v, None));

    let mut v = base_vp.clone();
    v["verifiableCredential"][0]["type"] = json!(["VerifiableCredential", "ExtraType"]);
    cases.push(("alteredTypeProperty", "The derived credential's type gains an extra value. The shape is valid, but type is not signed, so verifiers must not rely on it.", v, None));

    let mut summary = vec![];
    for (name, desc, vp, req_override) in cases {
        let req: PresentationRequest = match &req_override {
            Some(r) => from_json(r),
            None => from_json(&serde_json::to_value(&pred_req).unwrap()),
        };
        let r = verify_vp(&vp, &req, &schemas, &cred_defs, None, None);
        let case_dir = neg.join(name);
        write_json(&case_dir, "presentation.json", &vp);
        if let Some(rq) = &req_override {
            write_json(&case_dir, "presentationRequest.json", rq);
        }
        summary.push(json!({
            "name": name,
            "description": desc,
            "presentationRequest": if req_override.is_some() {
                format!("negative/{name}/presentationRequest.json")
            } else {
                "derivedPredicate/presentationRequest.json".to_string()
            },
            "presentation": format!("negative/{name}/presentation.json"),
            "expected": spec_expected(name),
            "anoncredsRs": r,
        }));
    }
    write_json(&neg, "cases.json", &summary);

    // Revealed integer retyped as a string.
    let d = out.join("negative").join("retypedRevealedInteger");
    let req = pres_request(&d, json!({
        "name": "year-reveal", "version": "1.0",
        "requested_attributes": { "attr_year": { "name": "year" } },
        "requested_predicates": {}
    }));
    let vp = present(&d, &req, &[Present {
        cred: &degree_cred, revealed: &["attr_year"], unrevealed: &[], predicates: &[],
        timestamp: None, rev_state: None,
    }], &link_secret, &schemas, &cred_defs);
    let mut v = vp.clone();
    v["verifiableCredential"][0]["credentialSubject"]["year"] = json!("2020");
    let r_orig = verify_vp(&vp, &req, &schemas, &cred_defs, None, None);
    let r = verify_vp(&v, &req, &schemas, &cred_defs, None, None);
    write_json(&d, "presentationRetyped.json", &v);
    write_json(&d, "verifyResult.json", &json!({
        "original": r_orig,
        "retyped": r,
        "expected": "accept",
        "note": "year 2020 (number) and \"2020\" (string) encode to the same value, so both verify."
    }));

    for (n, r) in &results {
        println!("{n}: {r}");
    }
    println!("{}", serde_json::to_string_pretty(&summary).unwrap());
    generate_vpr(out);
}

// ---------------------------------------------------------------- VPR mapping

/// Derive Presentation Request: maps the `QueryByExample` items for
/// `anoncreds-2023` in a VCALM verifiable presentation request to an
/// AnonCreds presentation request. `to` is the end of the non-revocation
/// interval; the verifier uses the time it created the request.
fn derive_pres_request(vpr: &Value, to: u64) -> Result<Value, String> {
    let nonce = vpr["challenge"].as_str().ok_or("challenge missing")?;
    if nonce.is_empty() || !nonce.bytes().all(|b| b.is_ascii_digit()) {
        return Err("challenge is not a decimal string".into());
    }
    let mut attrs = serde_json::Map::new();
    let mut preds = serde_json::Map::new();
    let queries = vpr["query"].as_array().ok_or("query missing")?;
    for (i, q) in queries.iter().enumerate() {
        // Other queries, such as DIDAuthentication, are not for this
        // cryptosuite; they keep their index but add nothing.
        let cq = &q["credentialQuery"];
        let anoncreds = cq["acceptedCryptosuites"].as_array().is_some_and(|suites| {
            suites.iter().any(|s| s["cryptosuite"] == "anoncreds-2023" || *s == "anoncreds-2023")
        });
        if q["type"] != "QueryByExample" || !anoncreds {
            continue;
        }
        let mut groups = vec![];
        for (member, key, tag) in [
            ("acceptedIssuers", "issuer", "issuer_id"),
            ("acceptedSchemas", "schema", "schema_id"),
            ("acceptedVerificationMethods", "verificationMethod", "cred_def_id"),
        ] {
            if let Some(list) = cq[member].as_array() {
                let alts: Vec<Value> = list.iter().map(|e| json!({ tag: e[key] })).collect();
                groups.push(json!({ "$or": alts }));
            }
        }
        let restrictions = match groups.len() {
            0 => None,
            1 => Some(groups.remove(0)),
            _ => Some(json!({ "$and": groups })),
        };
        let subject = cq["example"]["credentialSubject"]
            .as_object()
            .ok_or(format!("query {i} has no example.credentialSubject"))?;
        for (name, value) in subject {
            let mut entry = json!({ "name": name });
            if let Some(r) = &restrictions {
                entry["restrictions"] = r.clone();
            }
            match value {
                Value::String(s) if s.is_empty() => {
                    attrs.insert(format!("q{i}-{name}"), entry);
                }
                Value::Object(ops) if !ops.is_empty() => {
                    for (op, bound) in ops {
                        let p_type = match op.as_str() {
                            "$gte" => ">=",
                            "$gt" => ">",
                            "$lte" => "<=",
                            "$lt" => "<",
                            _ => return Err(format!("unknown operator {op}")),
                        };
                        let bound = bound
                            .as_i64()
                            .filter(|b| i32::try_from(*b).is_ok())
                            .ok_or(format!("bound of {name} {op} is not a 32-bit integer"))?;
                        let mut e = entry.clone();
                        e["p_type"] = json!(p_type);
                        e["p_value"] = json!(bound);
                        preds.insert(format!("q{i}-{name}-{}", &op[1..]), e);
                    }
                }
                _ => return Err(format!("unsupported value for {name}")),
            }
        }
    }
    Ok(json!({
        "nonce": nonce,
        "name": "vcalm-exchange",
        "version": "1.0",
        "requested_attributes": attrs,
        "requested_predicates": preds,
        "non_revoked": { "to": to },
    }))
}

fn sample_vpr(challenge: &str) -> Value {
    json!({
        "query": [{
            "type": "QueryByExample",
            "credentialQuery": {
                "reason": "Show your degree and prove that you are 18 or older.",
                "example": {
                    "credentialSubject": { "name": "", "degree": "", "age": { "$gte": 18 } }
                },
                "acceptedIssuers": [{ "issuer": UNI_ISSUER }],
                "acceptedSchemas": [{ "schema": DEGREE_SCHEMA_ID }],
                "acceptedVerificationMethods": [{ "verificationMethod": DEGREE_REV_CRED_DEF_ID }],
                "acceptedCryptosuites": [{ "cryptosuite": "anoncreds-2023" }]
            }
        }, {
            "type": "QueryByExample",
            "credentialQuery": {
                "reason": "Show your role.",
                "example": { "credentialSubject": { "role": "" } },
                "acceptedIssuers": [{ "issuer": EMP_ISSUER }],
                "acceptedCryptosuites": [{ "cryptosuite": "anoncreds-2023" }]
            }
        }],
        "challenge": challenge
    })
}

/// Writes `vprPresentation/` from the keys and credentials already in `out`.
fn generate_vpr(out: &Path) {
    let keys = out.join("keys");
    let d = out.join("vprPresentation");
    if d.exists() {
        fs::remove_dir_all(&d).unwrap();
    }
    let ls = read_json(&keys.join("holderLinkSecret.json"));
    let link_secret = LinkSecret::try_from(ls["linkSecret"].as_str().unwrap()).unwrap();
    let load_cred = |p: &str| -> W3CCredential {
        let mut v = read_json(&out.join(p));
        swap_context(&mut v, false);
        from_json(&v)
    };
    let degree_cred = load_cred("revocation/processedCredential.json");
    let badge_cred = load_cred("multiCredential/badgeIssuance/processedCredential.json");
    let rev_state: anoncreds::types::CredentialRevocationState =
        from_json(&read_json(&out.join("revocation/revocationState.json")));
    let list1: RevocationStatusList = from_json(&read_json(&out.join("revocation/statusListIssued.json")));
    let rev_def: RevocationRegistryDefinition = from_json(&read_json(&keys.join("degreeRevRegDef.json")));
    let (schemas, cred_defs) = load_public(&keys);

    let nonce = verifier::generate_nonce().unwrap().to_string();
    let vpr = sample_vpr(&nonce);
    write_json(&d, "verifiablePresentationRequest.json", &vpr);
    let verifier_req_json = derive_pres_request(&vpr, T_VERIFIER_REQUEST).unwrap();
    let holder_req_json = derive_pres_request(&vpr, T_HOLDER_REQUEST).unwrap();
    let verifier_req: PresentationRequest = from_json(&verifier_req_json);
    let holder_req: PresentationRequest = from_json(&holder_req_json);
    write_json(&d, "presentationRequest.json", &verifier_req);
    write_json(&d, "holderPresentationRequest.json", &holder_req);
    write_json(&d, "requestTimes.json", &json!({
        "verifier": T_VERIFIER_REQUEST, "holder": T_HOLDER_REQUEST
    }));

    let vp = present(&d, &holder_req, &[
        Present { cred: &degree_cred, revealed: &["q0-name", "q0-degree"], unrevealed: &[],
                  predicates: &["q0-age-gte"], timestamp: Some(T_ISSUED), rev_state: Some(&rev_state) },
        Present { cred: &badge_cred, revealed: &["q1-role"], unrevealed: &[],
                  predicates: &[], timestamp: None, rev_state: None },
    ], &link_secret, &schemas, &cred_defs);
    let rev_defs = HashMap::from([(RevocationRegistryDefinitionId::new(DEGREE_REV_REG_ID).unwrap(), rev_def)]);
    let r = verify_vp(&vp, &verifier_req, &schemas, &cred_defs, Some(&rev_defs), Some(vec![list1]));
    write_json(&d, "verifyResult.json", &json!({ "result": r }));
    println!("vprPresentation: {r}");
}

fn load_public(keys: &Path) -> (HashMap<SchemaId, Schema>, HashMap<CredentialDefinitionId, CredentialDefinition>) {
    let load_schema = |n: &str| -> Schema { from_json(&read_json(&keys.join(n))) };
    let load_cd = |n: &str| -> CredentialDefinition { from_json(&read_json(&keys.join(n))) };
    (
        HashMap::from([
            (SchemaId::new(DEGREE_SCHEMA_ID).unwrap(), load_schema("degreeSchema.json")),
            (SchemaId::new(BADGE_SCHEMA_ID).unwrap(), load_schema("badgeSchema.json")),
        ]),
        HashMap::from([
            (CredentialDefinitionId::new(DEGREE_CRED_DEF_ID).unwrap(), load_cd("degreeCredDef.json")),
            (CredentialDefinitionId::new(DEGREE_REV_CRED_DEF_ID).unwrap(), load_cd("degreeRevocableCredDef.json")),
            (CredentialDefinitionId::new(BADGE_CRED_DEF_ID).unwrap(), load_cd("badgeCredDef.json")),
        ]),
    )
}

// ---------------------------------------------------------------- verify

fn check(dir: &Path) -> usize {
    let mut failures = 0;
    let mut ok = |name: &str, cond: bool, detail: String| {
        if cond {
            println!("ok   {name}");
        } else {
            println!("FAIL {name}: {detail}");
            failures += 1;
        }
    };
    let keys = dir.join("keys");
    let load_schema = |n: &str| -> Schema { from_json(&read_json(&keys.join(n))) };
    let load_cd = |n: &str| -> CredentialDefinition { from_json(&read_json(&keys.join(n))) };
    let schemas: HashMap<SchemaId, Schema> = HashMap::from([
        (SchemaId::new(DEGREE_SCHEMA_ID).unwrap(), load_schema("degreeSchema.json")),
        (SchemaId::new(BADGE_SCHEMA_ID).unwrap(), load_schema("badgeSchema.json")),
    ]);
    let cred_defs: HashMap<CredentialDefinitionId, CredentialDefinition> = HashMap::from([
        (CredentialDefinitionId::new(DEGREE_CRED_DEF_ID).unwrap(), load_cd("degreeCredDef.json")),
        (CredentialDefinitionId::new(DEGREE_REV_CRED_DEF_ID).unwrap(), load_cd("degreeRevocableCredDef.json")),
        (CredentialDefinitionId::new(BADGE_CRED_DEF_ID).unwrap(), load_cd("badgeCredDef.json")),
    ]);
    let rev_def: RevocationRegistryDefinition = from_json(&read_json(&keys.join("degreeRevRegDef.json")));
    let rev_defs = HashMap::from([(RevocationRegistryDefinitionId::new(DEGREE_REV_REG_ID).unwrap(), rev_def)]);

    // Attribute encoding.
    for row in read_json(&dir.join("attributeEncoding.json")).as_array().unwrap() {
        let raw = row["raw"].as_str().unwrap();
        let got = encode(raw);
        ok(&format!("encode {raw:?}"), got == row["encoded"], got);
    }
    for sub in ["base", "revocation", "multiCredential/badgeIssuance"] {
        let d = dir.join(sub);
        let input = read_json(&d.join("credentialSubjectInput.json"));
        ok(&format!("{sub} encodedAttributes"),
           encoded_attributes(&input) == read_json(&d.join("encodedAttributes.json")), String::new());
    }

    // proofValue decodings.
    let decoded_checks: Vec<(String, Value, String)> = {
        let mut v = vec![];
        for sub in ["base", "revocation", "multiCredential/badgeIssuance"] {
            for stage in ["issued", "processed"] {
                let doc = read_json(&dir.join(sub).join(format!("{stage}Credential.json")));
                v.push((format!("{sub}/{stage}"), first_proof(&doc).clone(), format!("{sub}/{stage}")));
            }
        }
        for sub in ["derivedReveal", "derivedPredicate", "revocation", "revocationRevoked", "multiCredential"] {
            let vp = read_json(&dir.join(sub).join("presentation.json"));
            for (i, vc) in vp["verifiableCredential"].as_array().unwrap().iter().enumerate() {
                v.push((format!("{sub}/credential{i}"), first_proof(vc).clone(), format!("{sub}/credential{i}")));
            }
            v.push((format!("{sub}/presentation"), vp["proof"].clone(), format!("{sub}/presentation")));
        }
        v
    };
    for (name, proof, prefix) in decoded_checks {
        let (wire, sem) = decode_proof_value(proof["proofValue"].as_str().unwrap());
        let p = dir.join(format!("{prefix}ProofValueWire.json"));
        let q = dir.join(format!("{prefix}ProofValueDecoded.json"));
        ok(&format!("{name} wire"), wire == read_json(&p), String::new());
        ok(&format!("{name} decoded"), sem == read_json(&q), String::new());
    }

    // Presentations.
    let lists = |names: &[&str]| -> Vec<RevocationStatusList> {
        names.iter().map(|n| from_json(&read_json(&dir.join(n)))).collect()
    };
    let cases: Vec<(&str, Option<Vec<RevocationStatusList>>)> = vec![
        ("derivedReveal", None),
        ("derivedPredicate", None),
        ("revocation", Some(lists(&["revocation/statusListIssued.json"]))),
        ("revocationRevoked", Some(lists(&["revocation/statusListIssued.json", "revocationRevoked/statusListRevoked.json"]))),
        ("multiCredential", None),
    ];
    for (sub, rl) in cases {
        let d = dir.join(sub);
        let req: PresentationRequest = from_json(&read_json(&d.join("presentationRequest.json")));
        let vp = read_json(&d.join("presentation.json"));
        let has_rev = rl.is_some();
        let r = verify_vp(&vp, &req, &schemas, &cred_defs, has_rev.then_some(&rev_defs), rl);
        let want = read_json(&d.join("verifyResult.json"))["result"].clone();
        ok(&format!("{sub} verify"), json!(r) == want, format!("got {r}, want {want}"));
    }
    for case in read_json(&dir.join("negative/cases.json")).as_array().unwrap() {
        let req: PresentationRequest =
            from_json(&read_json(&dir.join(case["presentationRequest"].as_str().unwrap())));
        let vp = read_json(&dir.join(case["presentation"].as_str().unwrap()));
        let r = verify_vp(&vp, &req, &schemas, &cred_defs, None, None);
        let name = case["name"].as_str().unwrap();
        ok(&format!("negative/{name}"), json!(r) == case["anoncredsRs"],
           format!("got {r}, recorded {}", case["anoncredsRs"]));
    }
    // Derive Presentation Request.
    let d = dir.join("vprPresentation");
    let vpr = read_json(&d.join("verifiablePresentationRequest.json"));
    let times = read_json(&d.join("requestTimes.json"));
    for (who, file) in [("verifier", "presentationRequest.json"), ("holder", "holderPresentationRequest.json")] {
        let got = derive_pres_request(&vpr, times[who].as_u64().unwrap()).unwrap();
        let req: PresentationRequest = from_json(&got);
        ok(&format!("vprPresentation derive {who}"),
           serde_json::to_value(&req).unwrap() == read_json(&d.join(file)), String::new());
    }
    let req: PresentationRequest = from_json(&read_json(&d.join("presentationRequest.json")));
    let r = verify_vp(&read_json(&d.join("presentation.json")), &req, &schemas, &cred_defs,
        Some(&rev_defs), Some(lists(&["revocation/statusListIssued.json"])));
    let want = read_json(&d.join("verifyResult.json"))["result"].clone();
    ok("vprPresentation verify", json!(r) == want, format!("got {r}, want {want}"));

    let d = dir.join("negative/retypedRevealedInteger");
    let req: PresentationRequest = from_json(&read_json(&d.join("presentationRequest.json")));
    let want = read_json(&d.join("verifyResult.json"));
    let r1 = verify_vp(&read_json(&d.join("presentation.json")), &req, &schemas, &cred_defs, None, None);
    let r2 = verify_vp(&read_json(&d.join("presentationRetyped.json")), &req, &schemas, &cred_defs, None, None);
    ok("negative/retypedRevealedInteger original", json!(r1) == want["original"], r1);
    ok("negative/retypedRevealedInteger retyped", json!(r2) == want["retyped"], r2);

    failures
}
