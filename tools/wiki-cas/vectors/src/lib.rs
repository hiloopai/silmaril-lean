//! Replays byte-level record vectors produced by Silmaril's own encoders through Covalence's
//! DRISL and CID crates (`covalence-lib-dasl`, `covalence-lib-cid`).
//!
//! A vector is DRISL bytes plus the CID its producer printed. [`replay`] decodes the bytes,
//! requires the re-encoding to be byte-identical and the BLAKE3/DRISL CID to equal the printed
//! one. Record-level constraints come from the producer's schema: [`lexicon`] ports Silmaril's
//! Lexicon validator. The vectors and their provenance live in `data/`.
//!
//! P10's bounded DASL profile nests at most [`PROFILE_MAX_DEPTH`] (126) lists and maps; deeper
//! blocks are out of profile and must fail to decode with `TooDeep`. [`replay_block`] checks the
//! raw CID of the bytes before decoding, so a rejected block is still identified.
#![forbid(unsafe_code)]

pub mod lexicon;

use covalence_lib_cid::{Bdasl, Cid, Codec, HashFn};
use covalence_lib_dasl::{MAX_DEPTH, Value};

/// The deepest nesting of lists and maps (a scalar has depth 0, `[]` depth 1) that P10's
/// interoperable writers and readers accept: the deliberate bound of its bounded DASL profile.
pub const PROFILE_MAX_DEPTH: usize = 126;

const _: () = assert!(PROFILE_MAX_DEPTH == MAX_DEPTH);

/// Why a vector does not replay.
#[derive(Debug, thiserror::Error)]
pub enum ReplayError {
    /// The vector's CID text is not a BDASL CID.
    #[error("vector CID text is invalid")]
    CidText(#[source] covalence_lib_cid::Error),
    /// The bytes are not exactly one canonical DRISL value.
    #[error("bytes are not one canonical DRISL value")]
    Decode(#[source] covalence_lib_dasl::Error),
    /// The decoded value encodes to different bytes.
    #[error("re-encoding differs from the vector bytes")]
    Reencode,
    /// The bytes do not hash to the vector's CID.
    #[error("CID mismatch: vector {expected}, bytes {actual}")]
    CidMismatch {
        /// The CID the producer printed.
        expected: Cid<Bdasl>,
        /// The BLAKE3/DRISL CID of the bytes.
        actual: Cid<Bdasl>,
    },
}

/// Decode `bytes`, check that they are the canonical encoding of the result and that their
/// BLAKE3/DRISL CID is `cid`.
pub fn replay(bytes: &[u8], cid: &str) -> Result<Value, ReplayError> {
    let expected: Cid<Bdasl> = cid.parse().map_err(ReplayError::CidText)?;
    let value = Value::decode(bytes).map_err(ReplayError::Decode)?;
    if value.encode().map_err(ReplayError::Decode)? != bytes {
        return Err(ReplayError::Reencode);
    }
    let actual = value.cid().map_err(ReplayError::Decode)?;
    if actual != expected {
        return Err(ReplayError::CidMismatch { expected, actual });
    }
    Ok(value)
}

/// The BLAKE3/DRISL CID of `bytes` as they are, without decoding them.
pub fn raw_cid(bytes: &[u8]) -> Cid<Bdasl> {
    Cid::<Bdasl>::of(Codec::Drisl, HashFn::Blake3, bytes)
}

/// [`replay`] for a block its producer hashed: first require the raw bytes to hash to `cid`,
/// then decode. A block that fails to decode (for example `TooDeep`) is still identified.
pub fn replay_block(bytes: &[u8], cid: &str) -> Result<Value, ReplayError> {
    let expected: Cid<Bdasl> = cid.parse().map_err(ReplayError::CidText)?;
    let actual = raw_cid(bytes);
    if actual != expected {
        return Err(ReplayError::CidMismatch { expected, actual });
    }
    replay(bytes, cid)
}

/// The nesting depth of lists and maps in one well-formed definite-length CBOR item, by a scan
/// of its heads that does not decode values or bound the depth. Tags do not add depth. `None`
/// when `bytes` are not exactly one such item.
pub fn nesting_depth(bytes: &[u8]) -> Option<usize> {
    let mut at = 0;
    let mut open: Vec<u64> = Vec::new();
    let mut deepest = 0;
    loop {
        let (major, argument) = head(bytes, &mut at)?;
        let items = match major {
            2 | 3 => {
                at = at
                    .checked_add(usize::try_from(argument).ok()?)
                    .filter(|end| *end <= bytes.len())?;
                0
            }
            4 => argument,
            5 => argument.checked_mul(2)?,
            6 => continue,
            _ => 0,
        };
        if matches!(major, 4 | 5) {
            deepest = deepest.max(open.len() + 1);
            if items > 0 {
                open.push(items);
                continue;
            }
        }
        loop {
            let Some(left) = open.last_mut() else {
                return (at == bytes.len()).then_some(deepest);
            };
            *left -= 1;
            if *left > 0 {
                break;
            }
            open.pop();
        }
    }
}

/// Major type and argument of the head at `*at`; advances past it. Indefinite lengths fail.
fn head(bytes: &[u8], at: &mut usize) -> Option<(u8, u64)> {
    let initial = *bytes.get(*at)?;
    *at += 1;
    let size = match initial & 31 {
        info @ 0..24 => return Some((initial >> 5, info.into())),
        24 => 1,
        25 => 2,
        26 => 4,
        27 => 8,
        _ => return None,
    };
    let argument = bytes.get(*at..*at + size)?;
    *at += size;
    let argument = argument
        .iter()
        .fold(0, |value, byte| (value << 8) | u64::from(*byte));
    Some((initial >> 5, argument))
}

/// Lowercase or uppercase hex to bytes.
pub fn decode_hex(text: &str) -> Option<Vec<u8>> {
    if !text.len().is_multiple_of(2) || !text.bytes().all(|byte| byte.is_ascii_hexdigit()) {
        return None;
    }
    (0..text.len())
        .step_by(2)
        .map(|at| u8::from_str_radix(text.get(at..at + 2)?, 16).ok())
        .collect()
}
