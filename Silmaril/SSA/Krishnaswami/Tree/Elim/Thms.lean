module

public import Silmaril.SSA.Krishnaswami.Tree.Elim.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Tree.Elim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Elim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X : Type u} {α : Type*}

theorem elim_ret (x : X) (fr : X → α) (fn : (a : Act) → (R a → Tree R X) → α) (fb : α) :
    (ret x : Tree R X).elim fr fn fb = fr x :=
  proof_elim_ret x fr fn fb

theorem elim_node (a : Act) (κ : R a → Tree R X) (fr : X → α)
    (fn : (a : Act) → (R a → Tree R X) → α) (fb : α) : (node a κ).elim fr fn fb = fn a κ :=
  proof_elim_node a κ fr fn fb

theorem elim_bot (fr : X → α) (fn : (a : Act) → (R a → Tree R X) → α) (fb : α) :
    (⊥ : Tree R X).elim fr fn fb = fb :=
  proof_elim_bot fr fn fb

theorem elimRet_ret (x : X) (fr : X → α) (fo : α) : (ret x : Tree R X).elimRet fr fo = fr x :=
  elim_ret _ _ _ _

theorem elimRet_of_ne {t : Tree R X} (h : ∀ x, t ≠ ret x) (fr : X → α) (fo : α) :
    t.elimRet fr fo = fo :=
  proof_elimRet_of_ne h fr fo

end Tree

end SSA
