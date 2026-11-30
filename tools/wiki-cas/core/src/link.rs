//! Links and the identity profile: canonical DRISL records under codec `0x71` and raw blobs under
//! `0x55`, both named by BLAKE3-256 CIDv1.

use covalence_lib_cid::{Bdasl, Cid, Codec, Format, HashFn};

/// A link (DRISL tag 42) to a record or raw blob.
pub type Link = Cid<Bdasl>;

/// The `$type` namespace of every wiki record.
pub const NAMESPACE: &str = "inc.compsci.covalence.wiki.";

/// What a link field may name: a canonical DRISL record or a raw blob, always BLAKE3-256.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LinkKind {
    /// Canonical DRISL (`dag-cbor`, `0x71`) with BLAKE3.
    Record,
    /// Raw bytes (`0x55`) with BLAKE3.
    Raw,
}

impl LinkKind {
    /// The CID format of links of this kind.
    pub const fn format(self) -> Format {
        match self {
            LinkKind::Record => Format::DRISL_BLAKE3,
            LinkKind::Raw => Format::BLAKE3,
        }
    }

    /// Whether `link` has this kind's codec and hash.
    pub fn admits(self, link: &Link) -> bool {
        link.format() == self.format()
    }
}

/// The record link of canonical DRISL `bytes`.
pub fn record_link(bytes: &[u8]) -> Link {
    Link::of(Codec::Drisl, HashFn::Blake3, bytes)
}

/// The raw link of `bytes`.
pub fn raw_link(bytes: &[u8]) -> Link {
    Link::of(Codec::Raw, HashFn::Blake3, bytes)
}
