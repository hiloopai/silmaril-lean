module

public import Silmaril.Prelude.Bytes.Tokens.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Proofs.Prelude.Bytes.Tokens

/-! # KBytes ↔ KTokens theorems

Connections between `KBytes` and `KTokens` views. Two views are provided:

**UInt8 view** — one token per byte (the flat denotational projection):
- `toUInt8Tokens_toList`: the token list equals `KBytes.toList` (commuting diagram).
- `toUInt8Tokens_ofUInt8Tokens`: the round trip through `KTokens UInt8` is identity on tokens.
- `ofUInt8Tokens_wf`: the reconstructed tree is well-formed.
- `ofUInt8Tokens_toUInt8Tokens`: the other round trip is denotationally equivalent (`≈`), not
  necessarily structurally equal. The reconstructed tree is a right-chained flat rope.

**Packed-leaf view** — one token per rope leaf (the binary rope structure):
- `toPackedTokens_flatMap`: the byte denotation diagram (token bytes flatMap = `toList`).
- `toPackedTokens_ofPackedTokens`: genuine structural inverse for nonempty token sequences —
  `(ofPackedTokens toks).toPackedTokens = toks` when `0 < toks.size`. This is structural
  equality, not mere denotational equivalence.
- `ofPackedTokens_wf`: the reconstructed tree is well-formed.
- `ofPackedTokens_toPackedTokens`: the other round trip is denotationally equivalent (`≈`).
  Arbitrary `KBytes` shapes are not reconstructed: only right-chained trees with the same
  leaves are produced.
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
  simp only [toUInt8Tokens, ofUInt8Tokens, KTokens.toList_ofList, go_uint8_toList]

/-- The tree built from a `UInt8` token sequence is well-formed. -/
theorem ofUInt8Tokens_wf (toks : KTokens UInt8) : (ofUInt8Tokens toks).wf = true :=
  go_uint8_wf toks.toList

/-- The other round trip is denotationally equivalent but not structurally equal:
the result is a right-chained flat tree, not the original shape. -/
theorem ofUInt8Tokens_toUInt8Tokens (kb : KBytes) : ofUInt8Tokens kb.toUInt8Tokens ≈ kb := by
  show (ofUInt8Tokens kb.toUInt8Tokens).toList = kb.toList
  simp only [toUInt8Tokens, ofUInt8Tokens, KTokens.toList_ofList, go_uint8_toList]

/-! ## Packed-leaf token view -/

/-- Byte denotation diagram: the bytes of the packed tokens (flatMap of unpack) equal `toList`.
-/
theorem toPackedTokens_flatMap (kb : KBytes) :
    kb.toPackedTokens.toList.flatMap (fun pl => unpack pl.len pl.val) = kb.toList :=
  Silmaril.Proofs.Prelude.Bytes.Tokens.toPackedTokens_flatMap kb

/-- Genuine structural inverse: packed tokens → KBytes → packed tokens is identity, for
nonempty sequences. This is structural equality, not denotational equivalence. -/
theorem toPackedTokens_ofPackedTokens (toks : KTokens PackedLeaf) (h : 0 < toks.size) :
    (ofPackedTokens toks).toPackedTokens = toks := by
  apply KTokens.eq_of_toList_eq
  have hlen : 0 < toks.toList.length := by rwa [← KTokens.size_eq]
  exact toPackedTokens_go_toList toks.toList hlen

/-- The tree built from a `PackedLeaf` token sequence is well-formed. -/
theorem ofPackedTokens_wf (toks : KTokens PackedLeaf) : (ofPackedTokens toks).wf = true :=
  go_packed_wf toks.toList

/-- The other round trip is denotationally equivalent but not structurally equal:
the result is a right-chained tree with the same leaves, not the original shape.
Arbitrary `KBytes` shapes are not recovered from a flat token sequence alone. -/
theorem ofPackedTokens_toPackedTokens (kb : KBytes) : ofPackedTokens kb.toPackedTokens ≈ kb := by
  show (ofPackedTokens kb.toPackedTokens).toList = kb.toList
  simp only [ofPackedTokens, go_packed_toList]
  exact Silmaril.Proofs.Prelude.Bytes.Tokens.toPackedTokens_flatMap kb

end Silmaril.KBytes
