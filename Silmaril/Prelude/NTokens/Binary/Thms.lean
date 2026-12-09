module

public import Silmaril.Prelude.NTokens.Binary.Defs
import Silmaril.Prelude.NTokens.Thms
import Silmaril.Prelude.Tokens.Thms
import Silmaril.Proofs.Prelude.NTokens.Binary

/-! # N-ary ↔ binary token conversions: theorems

## `toKTokens` theorems (require `wf = true`)
All three are corollaries of `KTokens.ofList` and the denotation law.

## `ofKTokens` theorems (unconditional)
`ofKTokens kt` is always well-formed; its denotation, cached count, and
indexed lookup equal the binary sequence's.

## No structural inverse
`ofKTokens (toKTokens t)` is a flat branch and need not equal `t`; only
their `toList` denotations and derived count/lookup agree.
-/

@[expose] public section
namespace Silmaril.NTokens

open Silmaril.Proofs.Prelude.NTokens.Binary

universe u
variable {τ : Type u}

-- ============================================================
-- toKTokens: denotation, size, get?
-- ============================================================

/-- **Denotation**: flattening to binary preserves the ordered token list.
    Requires `wf = true` so that `toList` reflects the actual token order. -/
theorem toList_toKTokens {t : NTokens τ} (_ : t.wf = true) :
    (t.toKTokens).toList = t.toList :=
  KTokens.toList_ofList t.toList

/-- **Count**: the binary size equals the n-ary token count. -/
theorem size_toKTokens {t : NTokens τ} (hwf : t.wf = true) :
    (t.toKTokens).size = t.tokenCount := by
  rw [toKTokens, KTokens.size_eq, KTokens.toList_ofList, NTokens.toList_length hwf]

/-- **Lookup**: token-indexed lookup agrees across the binary/n-ary boundary. -/
theorem get?_toKTokens {t : NTokens τ} (hwf : t.wf = true) (k : Nat) :
    (t.toKTokens).get? k = t.get? k := by
  rw [toKTokens, KTokens.get?_eq, KTokens.toList_ofList, ← NTokens.get?_spec hwf]

-- ============================================================
-- ofKTokens: wf, toList, tokenCount, get?
-- ============================================================

/-- **Well-formed**: the flat branch built from a binary sequence is always wf. -/
theorem wf_ofKTokens (kt : KTokens τ) : (ofKTokens kt).wf = true := by
  show NTokens.wf (NTree.branch (kt.toList.map NTree.leaf)
    (List.replicate kt.toList.length 1) kt.toList.length) = true
  rw [NTokens.wf_branch]
  exact ⟨by simp, by simp, wfChildren_map_leaf kt.toList⟩

/-- **Denotation**: the flat branch has the same ordered token list. -/
theorem toList_ofKTokens (kt : KTokens τ) :
    (ofKTokens kt).toList = kt.toList := by
  show NTree.toListChildren (fun tok => [tok]) (kt.toList.map NTree.leaf) = kt.toList
  exact toListChildren_map_leaf kt.toList

/-- **Count**: the flat branch token count equals the binary size. -/
theorem tokenCount_ofKTokens (kt : KTokens τ) :
    (ofKTokens kt).tokenCount = kt.size := by
  have hwf := wf_ofKTokens kt
  rw [← NTokens.toList_length hwf, toList_ofKTokens, KTokens.size_eq]

/-- **Lookup**: indexed access on the flat branch equals the binary lookup. -/
theorem get?_ofKTokens (kt : KTokens τ) (k : Nat) :
    (ofKTokens kt).get? k = kt.get? k := by
  rw [NTokens.get?_spec (wf_ofKTokens kt), toList_ofKTokens, ← KTokens.get?_eq]

end Silmaril.NTokens
