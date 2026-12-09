module

public import Silmaril.Prelude.NTokens.Defs
import Silmaril.Prelude.NTree.Thms
import Init.Omega

/-! Proof helpers for `Silmaril.NTokens`.  Imported (non-publicly) by `Thms.lean`. -/

public section
namespace Silmaril.Proofs.Prelude.NTokens

open Silmaril Silmaril.NTokens Silmaril.NTree

universe u
variable {τ : Type u}

/-! ## tokenLeafGet specification -/

theorem tokenLeafGet_spec (k : Nat) (p : τ) :
    NTokens.tokenLeafGet k p = ([p])[k]? := by
  simp only [NTokens.tokenLeafGet]
  cases k with
  | zero => simp
  | succ n => simp

/-! ## wf and tokenCount -/

theorem wf_leaf_eq (p : τ) : NTokens.wf (NTree.leaf p) = true := rfl

theorem wf_branch_iff (cs : List (NTokens τ)) (csz : List Nat) (tot : Nat) :
    NTokens.wf (NTree.branch cs csz tot) = true ↔
    cs.length = csz.length ∧ csz.sum = tot ∧
    NTree.wfChildren NTokens.tokenLeafSize cs csz = true :=
  NTree.wf_branch NTokens.tokenLeafSize cs csz tot

theorem tokenCount_eq_tokenMeasure_of_wf {t : NTokens τ} (hwf : t.wf = true) :
    t.tokenCount = t.tokenMeasure := by
  match t with
  | NTree.leaf p => rfl
  | NTree.branch cs csz tot =>
    rw [wf_branch_iff] at hwf
    obtain ⟨_, hsum, hwfc⟩ := hwf
    simp only [NTokens.tokenCount, NTokens.tokenMeasure, NTree.measure]
    rw [← hsum]
    exact (NTree.wfChildren_measureList_eq hwfc).symm

/-! ## toList -/

theorem toList_leaf (p : τ) : NTokens.toList (NTree.leaf p) = [p] := rfl

theorem toList_branch (cs : List (NTokens τ)) (csz : List Nat) (tot : Nat) :
    NTokens.toList (NTree.branch cs csz tot) =
      NTree.toListChildren (fun tok => [tok]) cs := rfl

theorem toList_length_wf {t : NTokens τ} (hwf : t.wf = true) :
    t.toList.length = t.tokenCount := by
  have hlen := NTree.toList_length_eq (β := τ)
    (leafSize := NTokens.tokenLeafSize) (leafItems := fun tok => [tok])
    (by simp [NTokens.tokenLeafSize]) hwf
  -- hlen : (NTree.toList (fun tok => [tok]) t).length = NTree.measure tokenLeafSize t
  -- t.toList is definitionally NTree.toList (fun tok => [tok]) t, so exact handles it
  exact hlen.trans (tokenCount_eq_tokenMeasure_of_wf hwf).symm

/-! ## get? specification -/

theorem get?_eq_toList {t : NTokens τ} (hwf : t.wf = true) (k : Nat) :
    t.get? k = t.toList[k]? :=
  NTree.get?_spec
    (leafSize := NTokens.tokenLeafSize)
    (leafItems := fun tok => [tok])
    (by simp [NTokens.tokenLeafSize])
    (fun k p => tokenLeafGet_spec k p)
    hwf k

end Silmaril.Proofs.Prelude.NTokens
