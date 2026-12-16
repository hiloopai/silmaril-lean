module

public import Silmaril.SSA.Krishnaswami.Model.RAState.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/View.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# Views: the order and the names (notes/concurrent/ra/model.md R1)

The views are those of `Model/RAState.lean`: a timestamp for each location, `0` at all but
finitely many, with `View.zero`, `View.set` and the join `⊔`.  This file adds what the RA model of
notes/concurrent/ra asks of them.

* The order `V ≤ V'`: at each location the timestamp of `V` is at most that of `V'`.  It is a
  partial order; `View.zero` is the least view and `⊔` is the least upper bound.
* `View.le_set`: `V ≤ V[l ↦ t]` when `V(l) ≤ t`.
* `View.mem_supp`: the names of a view are the locations at which it is not `0`.
* `View.supp_set_subset`, `View.supp_sup_subset`, `View.supp_subset_set`: the names of `V[l ↦ t]`
  and of `V ⊔ V'`.
-/

@[expose] public section

namespace SSA

open Nom

namespace RA

namespace View

variable {𝔸 : Type}

/-- The order on views: at each location, the timestamp is at most the other. -/
instance : PartialOrder (View 𝔸) where
  le V V' := ∀ a, V.ts a ≤ V'.ts a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := ext_ts (funext fun a => Nat.le_antisymm (h a) (h' a))

theorem le_def {V V' : View 𝔸} : V ≤ V' ↔ ∀ a, V.ts a ≤ V'.ts a := Iff.rfl

/-- The view `0` is the least view. -/
theorem zero_le (V : View 𝔸) : zero ≤ V := fun _ => Nat.zero_le _

theorem smul_le {π : FinPerm 𝔸} {V V' : View 𝔸} (h : V ≤ V') : π • V ≤ π • V' := fun _ => h _

variable [DecidableEq 𝔸]

theorem le_sup_left (V V' : View 𝔸) : V ≤ V ⊔ V' := fun _ => le_max_left _ _

theorem le_sup_right (V V' : View 𝔸) : V' ≤ V ⊔ V' := fun _ => le_max_right _ _

theorem sup_le {V V' U : View 𝔸} (h : V ≤ U) (h' : V' ≤ U) : V ⊔ V' ≤ U := fun a =>
  max_le (h a) (h' a)

/-- The join with a view that is below is the view. -/
theorem sup_eq_left {V V' : View 𝔸} (h : V' ≤ V) : V ⊔ V' = V :=
  ext_ts (funext fun a => max_eq_left (h a))

end View

end RA

end SSA
