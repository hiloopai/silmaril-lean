module

public import Silmaril.SSA.RAPrograms.Initialization.Defs
import Silmaril.SSA.KrishnaswamiDec16.Std.AxAgree.Thms

public section

namespace SSA.RAF.Program.Proofs

open Nom Ref SSA.Std Initialization
variable {A : Type} [DecidableEq A] [Infinite A]
local notation "C" => Code Language.region A (Val A)

theorem exposed_support (x : A) : HasSupp (𝔸 := A) (exposed x) := by
  let γ : (modelD16 A).env [Ty.base SBase.loc] := (PUnit.unit, x)
  have hs := Tree.forget_supports (CTmD16.supports_den (delayed (A := A)) γ)
  exact ⟨supp γ, hs⟩

theorem exposed_shape (x : A) :
    ∃ κ : A ⊕ PUnit → C, exposed x = Tree.node ⟨.inr .fork, PUnit.unit⟩ κ ∧
      (∀ j, ∃ f : PUnit → C, κ (.inl j) = Tree.node ⟨.inl (.inl SEOpD16.write), (x, Val.num 0)⟩ f) ∧
      ∃ g : PUnit → C, κ (.inr .unit) = Tree.node ⟨.inl (.inl SEOpD16.write), (x, Val.num 1)⟩ g := by
  unfold exposed atLoc delayed
  erw [CTmD16.den_fork, Tree.forget_node]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro j
    simp only [Sum.elim_inl, CTmD16.den, ModelD16.act]
    erw [Tree.thrF_node, Tree.bind_node, Tree.forget_node]
    erw [val_pairD16, val_var_sD16, SSA.Std.val_var_zD16, val_numTD16]
    exact ⟨_, rfl⟩
  · simp only [Sum.elim_inr, child1D16, CTmD16.den, ModelD16.act]
    erw [Tree.thrF_node, Tree.bind_node, Tree.bind_node, Tree.forget_node]
    erw [val_pairD16, SSA.Std.val_var_zD16, val_numTD16]
    exact ⟨_, rfl⟩

end SSA.RAF.Program.Proofs
