module

public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Prelude.Tokens.Defs
public import Silmaril.Prelude.Bytes.Digits.Thms

/-! # KBytes ↔ KTokens connections

Two token views of kernel bytes, with clearly separated inverses.

**UInt8 view** (`toUInt8Tokens` / `ofUInt8Tokens`): one `UInt8` token per byte, exposing the
flat byte denotation. `toUInt8Tokens kb = KTokens.ofList kb.toList`. The token round trip
`toUInt8Tokens (ofUInt8Tokens toks) = toks` holds for all tokens. The KBytes round trip
`ofUInt8Tokens (toUInt8Tokens kb) ≈ kb` holds by denotational equivalence only — the
result is a compact flat leaf, not the original shape. **Do not claim that byte tokens
reconstruct arbitrary `KBytes` shapes.**

**Packed-leaf view** (`toPackedTokens` / `ofPackedTokens`): one `PackedLeaf` token per tree
leaf, exposing the rope's leaf sequence. `ofPackedTokens` is a right-inverse of `toPackedTokens`
on nonempty sequences: `(ofPackedTokens toks).toPackedTokens = toks` for `0 < toks.size`.
On the KBytes side, `ofPackedTokens` reconstructs a **right-chained tree** (one leaf per node).
The shape-preserving **structural inverse** holds in one direction: for a wf right-chained
`KBytes`, `ofPackedTokens (kb.toPackedTokens) = kb` (structural equality). Arbitrary KBytes
shapes are not recovered from a flat token sequence alone.

`IsRightChain` characterises exactly the trees produced by `ofPackedTokens`: every internal
node has a single leaf as its left child and a right-chained subtree as its right child.
-/

@[expose] public section

namespace Silmaril.KBytes

/-- A packed leaf token: `len` bytes stored little-endian in `val`. Corresponds directly to
the `KBytes.leaf (len val : Nat)` constructor. -/
structure PackedLeaf where
  len : Nat
  val : Nat
  deriving Repr, DecidableEq

/-! ## IsRightChain: the structural domain of `ofPackedTokens` -/

/-- A `KBytes` is right-chained if every internal node has a single leaf as its left child
and the right child is itself right-chained. This characterises exactly the trees produced
by `ofPackedTokens`. -/
def IsRightChain : KBytes → Prop
  | leaf _ _ => True
  | node _ l r => (∃ n v, l = KBytes.leaf n v) ∧ IsRightChain r

/-! ## UInt8 token view: one token per byte (the flat denotational projection) -/

/-- View a `KBytes` as a sequence of `UInt8` tokens, one per byte.
The token list equals `toList`, so this is the flat denotational projection.
See `Silmaril.Prelude.Bytes.Tokens.Thms` for the commuting diagram and round-trip theorems. -/
def toUInt8Tokens (t : KBytes) : KTokens UInt8 :=
  KTokens.ofList t.toList

/-- Build a compact flat-leaf `KBytes` from a `UInt8` token sequence: all bytes are packed
into a single leaf `leaf toks.toList.length (leVal toks.toList)`.

This is the inverse of `toUInt8Tokens` on the token side. On the `KBytes` side the round trip
yields a denotationally equivalent (`≈`) flat leaf — not the original shape. This is a
reference converter; apply `KBytes.canon c` afterward for a balanced multi-leaf canonical form. -/
def ofUInt8Tokens (toks : KTokens UInt8) : KBytes :=
  KBytes.leaf toks.toList.length (leVal toks.toList)

/-! ## Packed-leaf token view: one token per rope leaf -/

/-- Flatten a `KBytes` into one `PackedLeaf` token per tree leaf, in left-to-right order.
Each `leaf n v` becomes the token `⟨n, v⟩`. Internal node structure is not recorded.
See `Silmaril.Prelude.Bytes.Tokens.Thms` for the byte denotation diagram and inverse. -/
def toPackedTokens : KBytes → KTokens PackedLeaf
  | leaf n v => KTokens.ofList [⟨n, v⟩]
  | node _ l r => l.toPackedTokens ++ r.toPackedTokens

/-- Build a right-chained `KBytes` from a `PackedLeaf` token sequence, one leaf per token.

**Right-inverse**: `(ofPackedTokens toks).toPackedTokens = toks` for nonempty `toks`.
**Shape-preserving inverse**: `ofPackedTokens (kb.toPackedTokens) = kb` for wf right-chained `kb`.
See `Silmaril.Prelude.Bytes.Tokens.Thms` for both directions. -/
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
