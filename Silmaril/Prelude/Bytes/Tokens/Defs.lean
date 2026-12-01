module

public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Prelude.Tokens.Defs

/-! # KBytes ↔ KTokens connections

Two token views of kernel bytes, with clearly separated inverses:

**UInt8 view** (`toUInt8Tokens` / `ofUInt8Tokens`): one `UInt8` token per byte, exposing the
flat byte denotation. The token list equals `KBytes.toList`. The round trip is identity on the
token side (`toUInt8Tokens (ofUInt8Tokens toks) = toks`). Going the other way yields an
equivalent (`≈`, same bytes) right-chained tree with one 1-byte leaf per byte — not the
original shape. This is a denotational equivalence, not a structural identity.

**Packed-leaf view** (`toPackedTokens` / `ofPackedTokens`): one `PackedLeaf` token per tree
leaf, exposing the rope's binary leaf sequence. `ofPackedTokens` is a **genuine structural
inverse** of `toPackedTokens` on its range: `(ofPackedTokens toks).toPackedTokens = toks`
for every nonempty `KTokens PackedLeaf` (see `Silmaril.Prelude.Bytes.Tokens.Thms`). The
reverse direction gives a right-chained tree equivalent (`≈`) to the original — not
structurally equal. The two views are distinct: per-byte tokens expose the node payload,
while per-leaf tokens expose the binary rope structure.

Do not claim that arbitrary per-byte tokens reconstruct arbitrary `KBytes` shapes.
-/

@[expose] public section

namespace Silmaril.KBytes

/-- A packed leaf token: `len` bytes stored little-endian in `val`. Corresponds directly to
the `KBytes.leaf (len val : Nat)` constructor. -/
structure PackedLeaf where
  len : Nat
  val : Nat
  deriving Repr, DecidableEq

/-! ## UInt8 token view: one token per byte (the flat denotational projection) -/

/-- View a `KBytes` as a sequence of `UInt8` tokens, one per byte.
The token list equals `toList`, so this is the flat denotational projection.
See `Silmaril.Prelude.Bytes.Tokens.Thms` for the commuting diagram and round-trip theorems. -/
def toUInt8Tokens (t : KBytes) : KTokens UInt8 :=
  KTokens.ofList t.toList

/-- Build a right-chained `KBytes` from a `UInt8` token sequence, one 1-byte leaf per token.
This is the inverse of `toUInt8Tokens` on the token side. On the `KBytes` side the round trip
yields an equivalent but not necessarily equal tree (see `Silmaril.Prelude.Bytes.Tokens.Thms`).
-/
def ofUInt8Tokens (toks : KTokens UInt8) : KBytes := go toks.toList
where
  /-- Build the right-chained tree from a byte list. -/
  go : List UInt8 → KBytes
    | [] => KBytes.empty
    | [b] => KBytes.leaf 1 b.toNat
    | b :: b2 :: rest =>
      let r := go (b2 :: rest)
      KBytes.node (1 + r.len) (KBytes.leaf 1 b.toNat) r

/-! ## Packed-leaf token view: one token per rope leaf -/

/-- Flatten a `KBytes` into one `PackedLeaf` token per tree leaf, in left-to-right order.
Each `leaf n v` becomes the token `⟨n, v⟩`. Internal node structure is not recorded.
See `Silmaril.Prelude.Bytes.Tokens.Thms` for the byte denotation diagram and inverse. -/
def toPackedTokens : KBytes → KTokens PackedLeaf
  | leaf n v => KTokens.ofList [⟨n, v⟩]
  | node _ l r => l.toPackedTokens ++ r.toPackedTokens

/-- Build a right-chained `KBytes` from a `PackedLeaf` token sequence, one leaf per token.
This is the structural inverse of `toPackedTokens` on its range: for nonempty token sequences,
`(ofPackedTokens toks).toPackedTokens = toks` (see `Silmaril.Prelude.Bytes.Tokens.Thms`). -/
def ofPackedTokens (toks : KTokens PackedLeaf) : KBytes := go toks.toList
where
  /-- Build the right-chained tree from a packed-leaf list. -/
  go : List PackedLeaf → KBytes
    | [] => KBytes.empty
    | [pl] => KBytes.leaf pl.len pl.val
    | pl :: pl2 :: rest =>
      let r := go (pl2 :: rest)
      KBytes.node (pl.len + r.len) (KBytes.leaf pl.len pl.val) r

end Silmaril.KBytes
