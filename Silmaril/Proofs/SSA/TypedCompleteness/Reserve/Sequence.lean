module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Congruence

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {Y Z : sig.Ty} {f : SEOp} (v : Tm sig .pure Γ (sig.esrc f))

-- Both prefixes return the pair (original action result, reserved cell).
@[expose] def late : T Γ (.prod (sig.etrg f) X) :=
  .op f v (.op .alloc zero (.app .stoup (.pair (.var (.s .z)) (.var .z))))

@[expose] def early : T Γ (.prod (sig.etrg f) X) :=
  .op .alloc zero (.op f v.wk (.app .stoup (.pair (.var .z) (.var (.s .z)))))

@[expose] def split (t : T (Z :: Y :: Γ) A) : T (.prod Y Z :: Γ) A :=
  .letpair (.var .z) (t.ren Ren.wk.lift.lift)

theorem split_block {t : T (Z :: Y :: Γ) A} {d n : ℕ} (ht : Block A d n (realize (model N) t)) :
    Block A (d + 1) n (realize (model N) (split t)) := by
  unfold split realize
  rw [← TypedCompleteness.Proofs.realize_ren]
  exact .letpair _ (Direct.rename ht _)

variable {J K : sig.Ty}

theorem equal {r s : T Γ A} (eq : r = s) : LEqv r s := eq ▸ .refl r

private theorem receive (t : T (Z :: Y :: Γ) A)
    (u : Tm sig .pure (J :: K :: Γ) Y) (w : Tm sig .pure (J :: K :: Γ) Z) :
    LEqv (.app ((LTm.lam (split t)).wk.wk) (.pair u w))
      ((t.ren (Ren.wk.comp Ren.wk).lift.lift).subst₂ u w) := by
  refine .trans (.arr_beta _ _) ?_
  simp only [split, LTm.ren, LTm.subst₁, LTm.subst, Tm.ren, Tm.subst, Ren.lift, Subst.cons, Tm.up_pure]
  refine .trans (.letpair_beta _ _ _) ?_
  simp only [LTm.ren_ren, LTm.subst_ren, LTm.subst₂, LTm.subst_subst]
  apply equal
  congr 1
  funext D x
  cases x with
  | z => exact Tm.up_pure w
  | s x => cases x with
    | z => exact Tm.up_pure u
    | s _ => simp [Subst.renL, Subst.lift, Subst.comp, Subst.id, Subst.cons, Ren.comp, Ren.wk, Ren.lift, Tm.wk, Tm.ren, Tm.subst]

theorem late_beta (t : T (X :: sig.etrg f :: Γ) A) :
    LEqv (.slet (.lam (split t)) (late v)) (.op f v (.op .alloc zero t)) := by
  refine .trans (.slet_beta _ _) (.op_congr (S := sig) f (.refl _) (.op_congr (S := sig) .alloc (.refl _) ?_))
  refine .trans (receive t (.var (.s .z)) (.var .z)) ?_
  rw [LTm.subst₂, LTm.subst_ren]
  conv_rhs => rw [← LTm.subst_id t]
  apply equal
  congr 1
  funext D x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

theorem early_beta (t : T (X :: sig.etrg f :: Γ) A) :
    LEqv (.slet (.lam (split t)) (early v)) (.op .alloc zero (.op f v.wk (t.ren Ren.swap))) := by
  refine .trans (.slet_beta _ _) (.op_congr (S := sig) .alloc (.refl _) (.op_congr (S := sig) f (.refl _) ?_))
  refine .trans (receive t (.var .z) (.var (.s .z))) ?_
  rw [LTm.subst₂, LTm.subst_ren, ← LTm.subst_ofRen]
  apply equal
  congr 1
  funext D x
  cases x with
  | z => rfl
  | s x => cases x <;> rfl

end SSA.TypedCompleteness.Reserve.Proofs
