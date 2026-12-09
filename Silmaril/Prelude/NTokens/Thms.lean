module

public import Silmaril.Prelude.NTokens.Defs
import Silmaril.Proofs.Prelude.NTokens.Basic

/-! # N-ary token storage: theorems

Operations are specified by `NTokens.toList`.  Every theorem here is proved in
`Silmaril.Proofs.Prelude.NTokens.Basic`.
-/

@[expose] public section
namespace Silmaril.NTokens

open Silmaril.Proofs.Prelude.NTokens

universe u
variable {τ : Type u}

/-! ## wf -/

@[simp] theorem wf_leaf (p : τ) : wf (NTree.leaf p) = true := rfl

/-- A branch is well-formed iff cached lengths and sums agree with actual token counts. -/
theorem wf_branch (cs : List (NTokens τ)) (csz : List Nat) (tot : Nat) :
    wf (NTree.branch cs csz tot) = true ↔
    cs.length = csz.length ∧ csz.sum = tot ∧
    NTree.wfChildren tokenLeafSize cs csz = true :=
  Proofs.Prelude.NTokens.wf_branch_iff cs csz tot

/-! ## tokenCount -/

/-- For well-formed trees, the cached `tokenCount` equals the actual `tokenMeasure`. -/
theorem tokenCount_eq_measure {t : NTokens τ} (hwf : t.wf = true) :
    t.tokenCount = t.tokenMeasure :=
  Proofs.Prelude.NTokens.tokenCount_eq_tokenMeasure_of_wf hwf

/-! ## toList -/

@[simp] theorem toList_leaf_eq (p : τ) : toList (NTree.leaf p) = [p] := rfl

/-- For well-formed trees, `toList t` has length `t.tokenCount`. -/
theorem toList_length {t : NTokens τ} (hwf : t.wf = true) :
    t.toList.length = t.tokenCount :=
  Proofs.Prelude.NTokens.toList_length_wf hwf

/-! ## get? specification -/

/-- **Routing is correct**: `get? t k = t.toList[k]?` for well-formed trees.
    Uses cached token counts for routing; no flattening. -/
theorem get?_spec {t : NTokens τ} (hwf : t.wf = true) (k : Nat) :
    t.get? k = t.toList[k]? :=
  Proofs.Prelude.NTokens.get?_eq_toList hwf k

end Silmaril.NTokens
