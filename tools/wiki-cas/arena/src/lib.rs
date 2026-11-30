//! The wiki's canonical arena profile (arenaV1) for Lean kernel syntax.
//!
//! - [`Arena`]: strict DRISL decoding and canonical encoding of dense, one-based arenas.
//! - [`ArenaBuilder`] and [`Term`]: canonical construction with full hash-consing, so
//!   alpha-equivalent terms have the same bytes and CID.
//! - [`resolve`]: arenas by CID with checked bytes; missing bytes are retryable, never false.
//! - [`leanexport`]: lean4export 3.1 NDJSON to arenas, with binder aliases kept apart.
//! - [`ndjson`]: arenas back to NDJSON a Lean kernel checks.
//! - [`request`]: the checker ABI's checkRequestV1 and checkResponseV1.
#![forbid(unsafe_code)]

mod arena;
mod builder;
pub mod leanexport;
pub mod ndjson;
pub mod request;
pub mod resolve;
mod value;

pub use arena::{
    ARENA_TYPE, Arena, ArenaError, Decl, DeclKind, ImportId, Level, Link, MAX_LEVEL_DEPTH, Name,
    Ref, Row, drisl_cid,
};
pub use builder::{ArenaBuilder, Term};
