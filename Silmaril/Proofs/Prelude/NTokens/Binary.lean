module

public import Silmaril.Prelude.NTokens.Binary.Defs
import Silmaril.Prelude.NTokens.Thms
import Silmaril.Prelude.NTree.Thms
import Silmaril.Prelude.Tokens.Thms
import Init.Data.List.Lemmas

/-! Proof helpers for `Silmaril.NTokens.Binary`.
Imported (non-publicly) by `Silmaril.Prelude.NTokens.Binary.Thms`. -/

public section
namespace Silmaril.Proofs.Prelude.NTokens.Binary

open Silmaril Silmaril.NTokens Silmaril.NTree

universe u
variable {τ : Type u}

/-! ## Helpers for `ofKTokens` -/

/-- `NTree.toListChildren (fun tok => [tok]) (items.map NTree.leaf) = items`.
    The flat branch of singleton leaves has the original list as its denotation. -/
theorem toListChildren_map_leaf (items : List τ) :
    NTree.toListChildren (fun tok => [tok]) (items.map NTree.leaf) = items := by
  induction items with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons, NTree.toListChildren_cons_eq, NTree.toList_leaf_eq,
      List.singleton_append, ih]

/-- `(List.replicate n 1).sum = n`. -/
theorem sum_replicate_one (n : Nat) : (List.replicate n 1).sum = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.sum_cons, ih]; omega

/-- A flat branch of singleton leaves has well-formed children caches. -/
theorem wfChildren_map_leaf (items : List τ) :
    NTree.wfChildren NTokens.tokenLeafSize (items.map NTree.leaf)
      (List.replicate items.length 1) = true := by
  induction items with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [NTree.wfChildren_cons NTokens.tokenLeafSize (NTree.leaf v)
      (rest.map NTree.leaf) 1 (List.replicate rest.length 1)]
    exact ⟨NTree.wf_leaf_eq _ _, by simp [NTree.measure_leaf_eq, NTokens.tokenLeafSize], ih⟩

end Silmaril.Proofs.Prelude.NTokens.Binary
