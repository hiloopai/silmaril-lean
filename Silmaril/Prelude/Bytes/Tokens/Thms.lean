module

public import Silmaril.Prelude.Bytes.Tokens.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Prelude.Tokens.Thms
import Silmaril.Proofs.Prelude.Bytes.Tokens

/-! # KBytes ↔ KTokens theorems

Connections between `KBytes` and `KTokens` views.

**UInt8 view** — one token per byte (the flat denotational projection). `ofUInt8Tokens` is a
compact reference converter: it packs all bytes into a single flat leaf. Apply `KBytes.canon c`
afterward for a balanced chunked tree.
- `toUInt8Tokens_toList`: the token list equals `KBytes.toList` (commuting diagram).
- `toUInt8Tokens_ofUInt8Tokens`: round trip through `KTokens UInt8` is identity on tokens.
- `ofUInt8Tokens_wf`: the reconstructed flat-leaf tree is well-formed.
- `ofUInt8Tokens_toUInt8Tokens`: the other round trip is denotationally equivalent (`≈`) but
  not structurally equal. The result is a compact flat leaf, not the original shape.

**Packed-leaf view** — one token per rope leaf (the binary rope structure).
- `toPackedTokens_flatMap`: byte denotation diagram (token bytes flatMap = `toList`).
- `toPackedTokens_ofPackedTokens`: **right-inverse** — tokens → KBytes → tokens is identity
  for nonempty sequences. This shows `ofPackedTokens` is injective on its range; it does
  **not** prove that arbitrary `KBytes` shapes are preserved.
- `ofPackedTokens_isRightChain`: the reconstructed tree is always right-chained.
- `ofPackedTokens_wf`: the reconstructed tree is well-formed.
- `ofPackedTokens_toPackedTokens_eq`: **shape-preserving structural inverse** — for a wf
  right-chained `KBytes`, `ofPackedTokens (kb.toPackedTokens) = kb` (structural equality).
  Together with `toPackedTokens_ofPackedTokens` this shows `toPackedTokens` and `ofPackedTokens`
  are mutually inverse bijections between nonempty `KTokens PackedLeaf` and wf right-chained
  `KBytes`.
- `ofPackedTokens_toPackedTokens`: denotational equivalence (`≈`) for general `KBytes`.
  Arbitrary shapes are not recovered from a flat token sequence alone.
-/

@[expose] public section

namespace Silmaril.KBytes

open Silmaril.Proofs.Prelude.Bytes.Tokens

/-! ## UInt8 token view -/

/-- The `UInt8` token list of a `KBytes` equals its byte denotation `toList`.
Commuting diagram: `(toUInt8Tokens kb).toList = kb.toList`. -/
@[simp] theorem toUInt8Tokens_toList (t : KBytes) : t.toUInt8Tokens.toList = t.toList :=
  KTokens.toList_ofList t.toList

/-- Round trip through `KTokens UInt8` is identity on the token side. -/
theorem toUInt8Tokens_ofUInt8Tokens (toks : KTokens UInt8) :
    (ofUInt8Tokens toks).toUInt8Tokens = toks := by
  apply KTokens.eq_of_toList_eq
  rw [toUInt8Tokens_toList, ofUInt8Tokens_toList]

/-- The flat-leaf tree built from a `UInt8` token sequence is well-formed. -/
theorem ofUInt8Tokens_wf (toks : KTokens UInt8) : (ofUInt8Tokens toks).wf = true := rfl

/-- The other round trip is denotationally equivalent but not structurally equal:
the result is a compact flat leaf, not the original shape. Apply `KBytes.canon c` for a
balanced multi-leaf form. -/
theorem ofUInt8Tokens_toUInt8Tokens (kb : KBytes) : ofUInt8Tokens kb.toUInt8Tokens ≈ kb := by
  show (ofUInt8Tokens kb.toUInt8Tokens).toList = kb.toList
  rw [ofUInt8Tokens_toList, toUInt8Tokens_toList]

/-! ## Packed-leaf token view -/

/-- Byte denotation diagram: the bytes of the packed tokens (flatMap of unpack) equal `toList`.
-/
theorem toPackedTokens_flatMap (kb : KBytes) :
    kb.toPackedTokens.toList.flatMap (fun pl => unpack pl.len pl.val) = kb.toList :=
  Silmaril.Proofs.Prelude.Bytes.Tokens.toPackedTokens_flatMap kb

/-- Right-inverse: tokens → KBytes → tokens is identity for nonempty sequences.
`ofPackedTokens` is injective on its range; this does **not** claim that arbitrary `KBytes`
shapes are preserved. For the shape-preserving direction, see `ofPackedTokens_toPackedTokens_eq`. -/
theorem toPackedTokens_ofPackedTokens (toks : KTokens PackedLeaf) (h : 0 < toks.size) :
    (ofPackedTokens toks).toPackedTokens = toks := by
  apply KTokens.eq_of_toList_eq
  have hlen : 0 < toks.toList.length := by rwa [← KTokens.size_eq]
  exact toPackedTokens_go_toList toks.toList hlen

/-- The tree built by `ofPackedTokens` is always right-chained:
every internal node has a single leaf as its left child. -/
theorem ofPackedTokens_isRightChain (toks : KTokens PackedLeaf) :
    IsRightChain (ofPackedTokens toks) :=
  isRightChain_go toks.toList

/-- The tree built from a `PackedLeaf` token sequence is well-formed. -/
theorem ofPackedTokens_wf (toks : KTokens PackedLeaf) : (ofPackedTokens toks).wf = true :=
  go_packed_wf toks.toList

/-- Shape-preserving structural inverse: for a wf right-chained `KBytes`,
`ofPackedTokens (kb.toPackedTokens) = kb` (structural equality, not merely `≈`).

Together with `toPackedTokens_ofPackedTokens`, this shows `toPackedTokens` and `ofPackedTokens`
are mutually inverse bijections between nonempty `KTokens PackedLeaf` and wf right-chained
`KBytes`. Arbitrary `KBytes` shapes (non-right-chained) are not recovered. -/
theorem ofPackedTokens_toPackedTokens_eq (kb : KBytes) (hwf : kb.wf = true)
    (hrc : IsRightChain kb) : ofPackedTokens kb.toPackedTokens = kb :=
  go_toPackedTokens_eq kb hwf hrc

/-- The other round trip is denotationally equivalent but not structurally equal:
`ofPackedTokens` produces a right-chained tree, not the original arbitrary shape. -/
theorem ofPackedTokens_toPackedTokens (kb : KBytes) : ofPackedTokens kb.toPackedTokens ≈ kb := by
  show (ofPackedTokens kb.toPackedTokens).toList = kb.toList
  show (ofPackedTokens.go kb.toPackedTokens.toList).toList = kb.toList
  rw [go_packed_toList]
  exact Silmaril.Proofs.Prelude.Bytes.Tokens.toPackedTokens_flatMap kb

end Silmaril.KBytes
