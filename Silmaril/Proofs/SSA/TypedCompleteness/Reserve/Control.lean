module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Sequence

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {Y Z : sig.Ty}

theorem let_move (v : Tm sig .pure Γ Y) (r : T (X :: Y :: Γ) A) :
    LEqv (.let_ v (.op .alloc zero r)) (.op .alloc zero (.let_ v.wk (r.ren Ren.swap))) := by
  refine .trans (.let_beta _ _) (.symm (.trans (.op_congr (S := sig) .alloc (.refl _) (.let_beta _ _)) ?_))
  apply equal
  simp only [LTm.subst₁, LTm.subst, zero, Tm.subst, LTm.subst_ren]
  congr 2
  funext D x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

private theorem remove₂ (r : T (Z :: Y :: Γ) A) {H : sig.Ty} (v : Tm sig .pure Γ H) :
    (r.ren Ren.wk.lift.lift).subst ((Subst.id Γ).cons v).lift.lift = r := by
  rw [LTm.subst_ren]
  conv_rhs => rw [← LTm.subst_id r]
  congr 1
  funext D x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem case_move (v : Tm sig .pure Γ (.sum Y Z)) (r : T (X :: Y :: Γ) A) (s : T (X :: Z :: Γ) A) :
    LEqv (.case v (.op .alloc zero r) (.op .alloc zero s))
      (.op .alloc zero (.case v.wk (r.ren Ren.swap) (s.ren Ren.swap))) := by
  let t : T (.sum Y Z :: Γ) A := .op .alloc zero (.case (.var (.s .z))
    ((r.ren Ren.swap).ren Ren.wk.lift.lift) ((s.ren Ren.swap).ren Ren.wk.lift.lift))
  have hv : t.subst₁ v = .op .alloc zero (.case v.wk (r.ren Ren.swap) (s.ren Ren.swap)) := by
    simp only [t, LTm.subst₁, LTm.subst, zero, Tm.subst, Subst.lift, Subst.cons, Tm.up_pure, remove₂]
  rw [← hv]
  refine .trans (.case_congr (.refl _) (.symm ?_) (.symm ?_)) (.case_eta _ t)
  all_goals
    simp only [t, LTm.substTop, LTm.subst, zero, Tm.subst, Subst.lift, Subst.cons, Tm.up_pure]
    refine .op_congr (S := sig) .alloc (.refl _) ?_
  · refine .trans (.case_beta_l _ _ _) (equal ?_)
    simp only [LTm.subst₁, LTm.subst_subst, LTm.subst_ren]
    conv_rhs => rw [← LTm.subst_id r]
    congr 1
    funext D x
    rcases x with _ | (_ | _) <;>
      simp [Subst.renL, Subst.lift, Subst.comp, Subst.id, Subst.cons, Subst.wk, Ren.swap,
        Ren.wk, Ren.lift, Tm.wk, Tm.ren, Tm.subst]
  · refine .trans (.case_beta_r _ _ _) (equal ?_)
    simp only [LTm.subst₁, LTm.subst_subst, LTm.subst_ren]
    conv_rhs => rw [← LTm.subst_id s]
    congr 1
    funext D x
    rcases x with _ | (_ | _) <;>
      simp [Subst.renL, Subst.lift, Subst.comp, Subst.id, Subst.cons, Subst.wk, Ren.swap,
        Ren.wk, Ren.lift, Tm.wk, Tm.ren, Tm.subst]

@[expose] def turn : Ren (X :: Z :: Y :: Γ) (Z :: Y :: X :: Γ) :=
  Ren.swap.comp Ren.swap.lift

private theorem remove₃ (r : T (Z :: Y :: X :: Γ) A) {H : sig.Ty} (v : Tm sig .pure Γ H) :
    (r.ren Ren.wk.lift.lift.lift).subst ((Subst.id Γ).cons v).lift.lift.lift = r := by
  rw [LTm.subst_ren]
  conv_rhs => rw [← LTm.subst_id r]
  congr 1
  funext D x
  rcases x with _ | (_ | (_ | _)) <;> rfl

theorem pair_move (v : Tm sig .pure Γ (.prod Y Z)) (r : T (X :: Z :: Y :: Γ) A) :
    LEqv (.letpair v (.op .alloc zero r)) (.op .alloc zero (.letpair v.wk (r.ren turn))) := by
  let t : T (.prod Y Z :: Γ) A := .op .alloc zero (.letpair (.var (.s .z))
    ((r.ren turn).ren Ren.wk.lift.lift.lift))
  have hv : t.subst₁ v = .op .alloc zero (.letpair v.wk (r.ren turn)) := by
    simp only [t, LTm.subst₁, LTm.subst, zero, Tm.subst, Subst.lift, Subst.cons, Tm.up_pure, remove₃]
  rw [← hv]
  refine .trans (.letpair_congr (.refl _) (.symm ?_)) (.letpair_eta _ t)
  simp only [t, LTm.subst, zero, Tm.subst, Subst.lift, Subst.pair, Tm.up_pure]
  refine .op_congr (S := sig) .alloc (.refl _) (.trans (.letpair_beta _ _ _) (equal ?_))
  simp only [LTm.subst₂, LTm.subst_subst, LTm.subst_ren]
  conv_rhs => rw [← LTm.subst_id r]
  congr 1
  funext D x
  rcases x with _ | (_ | (_ | _)) <;>
    simp [Subst.renL, Subst.lift, Subst.comp, Subst.id, Subst.cons, Subst.wk₂, turn, Ren.swap,
      Ren.comp, Ren.wk, Ren.lift, Tm.wk, Tm.ren, Tm.subst]

end SSA.TypedCompleteness.Reserve.Proofs
