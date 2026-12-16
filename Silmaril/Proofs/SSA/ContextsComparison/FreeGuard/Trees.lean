module

public import Silmaril.SSA.ContextsComparison.FreeGuard.Defs

/-! # The order of heap operations in both region denotations -/

public section

namespace SSA.ContextsComparison.FreeGuard.Proofs

open Nom Ref SepAlg SSA.Std HeapInterference
open scoped ProdAlg

local notation "U" => LTy.arr (Ty.unit : sig.Ty)

private theorem den_restore {G : Ctx sig} (Q : Assn (model ℕ) G)
    (r : CTm (thr ℕ) G U .reg) (γ : (model ℕ).env G) {k : ℕ} {c : Code ℕ}
    (hq : (Q.wk (A := .unit)).fam γ = family k (some 0)) (hr : r.den γ = Tree.thrF c) :
    (CTm.havoc Q r).den γ = Tree.thrF (restore k c) := by
  rw [den_havoc, hq, hr, restore, giveUp, takeBack, Model.havocT,
    Tree.thrF_bind, Tree.bind_assoc, Tree.thrF_bind, Tree.thrF_bind]
  rfl

private theorem den_drop (r : CTm (thr ℕ) (.unit :: FreeGuard.ctx) U .reg)
    (γ : (model ℕ).env FreeGuard.ctx) {c : Code ℕ}
    (hr : r.den (γ, ()) = Tree.thrF c) :
    (CTm.op SEOp.free address r).den γ = Tree.thrF (dropCell γ.2 c) := by
  rw [den_op, dropCell, Tree.thrF_bind, address, Std.val_var_z]
  congr 1
  funext x
  exact hr

private theorem den_suffix (γ : (model ℕ).env (.unit :: FreeGuard.ctx)) :
    suffix.den γ = Tree.thrF (Tree.ret .unit : Code ℕ) := by
  rw [Tree.thrF_ret]
  simp only [suffix, CTm.retUnit, CTm.den, Model.val]

theorem den_havocFirst (γ : (model ℕ).env FreeGuard.ctx) :
    havocFirst.den γ = Tree.thrF (restore γ.1.2 (dropCell γ.2 (Tree.ret .unit))) :=
  den_restore footprint _ γ (family_eq γ.1 (some 0)) (den_drop suffix γ (den_suffix _))

theorem den_freeFirst (γ : (model ℕ).env FreeGuard.ctx) :
    freeFirst.den γ = Tree.thrF (dropCell γ.2 (restore γ.1.2 (Tree.ret .unit))) :=
  den_drop _ γ (den_restore footprint.wk suffix _ (family_eq γ.1 (some 0)) (den_suffix _))

variable {D : Finset ℕ} {k l : ℕ} {r : Code ℕ}

theorem supp_drop (hl : l ∈ D) (hr : Supports (↑D : Set ℕ) r) :
    Supports (↑D : Set ℕ) (dropCell l r) := by
  exact supports_bind' (supports_freeT hl) (fun π hπ _ => hr π hπ)

theorem supp_restore (hk : k ∈ D) (hr : Supports (↑D : Set ℕ) r) :
    Supports (↑D : Set ℕ) (restore k r) := by
  have hf := (family_support k (some 0)).trans (Finset.singleton_subset_iff.mpr hk)
  have hi : Supports (↑D : Set ℕ) (takeBack k (some 0) r) :=
    supports_bind' (Machine.supports_inhaleT hf) (fun π hπ _ => hr π hπ)
  exact supports_bind' (Machine.supports_exhaleT hf) (fun π hπ _ => hi π hπ)

end SSA.ContextsComparison.FreeGuard.Proofs
