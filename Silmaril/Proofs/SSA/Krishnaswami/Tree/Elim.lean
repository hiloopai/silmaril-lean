module

public import Silmaril.SSA.Krishnaswami.Tree.Elim.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Elim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X : Type u} {α : Type*}

theorem proof_elim_ret (x : X) (fr : X → α) (fn : (a : Act) → (R a → Tree R X) → α) (fb : α) :
    (ret x : Tree R X).elim fr fn fb = fr x := by
  have h : ∃ x', (ret x : Tree R X) = ret x' := ⟨x, rfl⟩
  unfold elim
  rw [dite_eq_left h]
  exact congrArg fr (ret_inj h.choose_spec).symm

theorem proof_elim_node (a : Act) (κ : R a → Tree R X) (fr : X → α)
    (fn : (a : Act) → (R a → Tree R X) → α) (fb : α) : (node a κ).elim fr fn fb = fn a κ := by
  have h1 : ¬ ∃ x, node a κ = ret x := fun ⟨x, h⟩ => ret_ne_node x a κ h.symm
  have h2 : ∃ a', ∃ κ' : R a' → Tree R X, node a κ = node a' κ' := ⟨a, κ, rfl⟩
  have key : ∀ a' (κ' : R a' → Tree R X), node a κ = node a' κ' → fn a' κ' = fn a κ := by
    intro a' κ' e
    obtain rfl := node_act_inj e
    rw [node_inj e]
  unfold elim
  rw [dite_eq_right h1, dite_eq_left h2]
  exact key _ _ h2.choose_spec.choose_spec

theorem proof_elim_bot (fr : X → α) (fn : (a : Act) → (R a → Tree R X) → α) (fb : α) :
    (⊥ : Tree R X).elim fr fn fb = fb := by
  have h1 : ¬ ∃ x, (⊥ : Tree R X) = ret x := fun ⟨x, h⟩ => bot_ne_ret x h
  have h2 : ¬ ∃ a, ∃ κ : R a → Tree R X, (⊥ : Tree R X) = node a κ :=
    fun ⟨a, κ, h⟩ => bot_ne_node a κ h
  unfold elim
  rw [dite_eq_right h1, dite_eq_right h2]

theorem proof_elimRet_of_ne {t : Tree R X} (h : ∀ x, t ≠ ret x) (fr : X → α) (fo : α) :
    t.elimRet fr fo = fo := by
  rcases Tree.cases t with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
  · exact proof_elim_bot _ _ _
  · exact (h x rfl).elim
  · exact proof_elim_node _ _ _ _ _

end Tree

end SSA
