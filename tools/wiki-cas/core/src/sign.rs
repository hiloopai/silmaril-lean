//! Ed25519 judgments and transition decisions. Signing is deterministic (RFC 8032) and uses no randomness; verification
//! is `verify_strict` (rejects small-order keys and non-canonical signatures).

pub use ed25519_dalek::{SigningKey, VerifyingKey};

use ed25519_dalek::{Signature, Signer};

use crate::codec::SchemaError;
use crate::link::Link;
use crate::records::{IssuerV1, JudgmentV1, Record, TransitionV1};

/// Why a judgment's or transition decision's signature does not hold.
#[derive(Debug, thiserror::Error)]
pub enum SignatureError {
    /// The signed record names another issuer record.
    #[error("signed record names issuer {named}, not {given}")]
    IssuerMismatch {
        /// The issuer link in the signed record.
        named: Link,
        /// The link of the issuer record supplied.
        given: Link,
    },
    /// The issuer's public key is not a valid Ed25519 point.
    #[error("issuer public key is not a valid Ed25519 key")]
    PublicKey(#[source] ed25519_dalek::SignatureError),
    /// The signature does not verify over the record's signing bytes.
    #[error("signature does not verify")]
    Invalid(#[source] ed25519_dalek::SignatureError),
    /// The signed record or issuer is outside its schema.
    #[error(transparent)]
    Schema(#[from] SchemaError),
}

/// The issuer record for a key.
pub fn issuer_record(name: impl Into<String>, key: &VerifyingKey) -> IssuerV1 {
    IssuerV1 {
        name: name.into(),
        public_key: key.to_bytes(),
    }
}

/// Sign a judgment that `issuer` vouches for `check` in the theory `context`.
pub fn sign_judgment(
    key: &SigningKey,
    issuer: Link,
    check: Link,
    context: Link,
) -> Result<JudgmentV1, SchemaError> {
    let mut judgment = JudgmentV1 {
        issuer,
        check,
        context,
        signature: [0; 64],
    };
    judgment.signature = key.sign(&judgment.signing_bytes()?).to_bytes();
    Ok(judgment)
}

/// Check that `issuer` is the record the judgment names and that its key signed the judgment.
pub fn verify_judgment(issuer: &IssuerV1, judgment: &JudgmentV1) -> Result<(), SignatureError> {
    verify_signed(
        issuer,
        judgment.issuer,
        &judgment.signing_bytes()?,
        &judgment.signature,
    )
}

/// Sign a transition decision as `key`: `transition`'s fields with the signature replaced.
pub fn sign_transition(
    key: &SigningKey,
    mut transition: TransitionV1,
) -> Result<TransitionV1, SchemaError> {
    transition.signature = [0; 64];
    transition.signature = key.sign(&transition.signing_bytes()?).to_bytes();
    Ok(transition)
}

/// Check that `issuer` is the record the decision names and that its key signed the decision.
/// This says who decided, not that the decision counts: [`crate::ActiveEpoch::install`] also
/// requires the issuer to be trusted by the replaced epoch's policy.
pub fn verify_transition(
    issuer: &IssuerV1,
    transition: &TransitionV1,
) -> Result<(), SignatureError> {
    verify_signed(
        issuer,
        transition.issuer,
        &transition.signing_bytes()?,
        &transition.signature,
    )
}

fn verify_signed(
    issuer: &IssuerV1,
    named: Link,
    message: &[u8],
    signature: &[u8; 64],
) -> Result<(), SignatureError> {
    let given = issuer.cid()?;
    if given != named {
        return Err(SignatureError::IssuerMismatch { named, given });
    }
    let key = VerifyingKey::from_bytes(&issuer.public_key).map_err(SignatureError::PublicKey)?;
    key.verify_strict(message, &Signature::from_bytes(signature))
        .map_err(SignatureError::Invalid)
}

/// A deterministic issuer for fixtures and tests. **Test only: never a production key.** Its
/// seed is published in this source, so anyone can sign as it; a policy that lists it admits
/// anything. Compiled only for this crate's tests and under the `test-issuer` feature.
#[cfg(any(test, feature = "test-issuer"))]
pub mod test_issuer {
    use super::{SigningKey, issuer_record};
    use crate::records::IssuerV1;

    /// The published seed.
    pub const SEED: [u8; 32] = *b"wiki-core TEST issuer, not prod!";

    /// The issuer record's name.
    pub const NAME: &str =
        "wiki-core test issuer (TEST ONLY: published seed, never a production key)";

    /// The signing key.
    pub fn signing_key() -> SigningKey {
        SigningKey::from_bytes(&SEED)
    }

    /// The issuer record.
    pub fn record() -> IssuerV1 {
        issuer_record(NAME, &signing_key().verifying_key())
    }
}
