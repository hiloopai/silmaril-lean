//! P10 fixture driver: imports a pinned Git revision through the P08 importer, materializes
//! the source from the store, builds and exports it with the pinned Lean toolchain, and runs
//! the wiki admission, checker-upgrade and storage-lifetime scenario on the resulting records.
#![forbid(unsafe_code)]

pub mod blocks;
pub mod checker;
pub mod lean;
pub mod scenario;
pub mod source;
