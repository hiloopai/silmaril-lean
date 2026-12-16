module

public import Silmaril.SSA.SSAClosure.Convert.Defs

/-! Reduce a call with a known tag using only the inherited pure β rules. -/

public section

namespace SSA.Closure.Proofs

open Schema

variable {S : Sig} {Γ Δ : Ctx S}

private theorem unpack_subst (E : Ctx S) (v : Tm S .pure Γ (frame E)) (σ : Subst Γ Δ) :
    (unpack E v).comp σ = unpack E (v.subst σ) := by
  induction E with
  | nil => funext _ x; exact nomatch x
  | cons A E ih =>
    erw [unpack, Subst.cons_comp, ih, Tm.pr₁_subst, Tm.pr₂_subst, unpack]
    rfl

private theorem unpack_congr (E : Ctx S) {v w : Tm S .pure Γ (frame E)} (h : PEqv v w) :
    SubstEqv (unpack E v) (unpack E w) := by
  induction E with
  | nil => exact fun _ x => nomatch x
  | cons A E ih => exact (ih (PEqv.pr₁_congr h)).cons (PEqv.pr₂_congr h)

private theorem unpack_pair (E : Ctx S) (v : Tm S .pure Γ (frame E))
    {A : S.Ty} (a : Tm S .pure Γ A) :
    SubstEqv (unpack (A :: E) (.pair v a)) ((unpack E v).cons a) :=
  (unpack_congr E (PEqv.pr₁_pair v a)).cons (PEqv.pr₂_pair v a)

theorem unpack_capture (E : Ctx S) (ρ : Ren E Γ) :
    SubstEqv (unpack E (capture E ρ).tm) (Subst.ofRen ρ) := by
  induction E with
  | nil => exact fun _ x => nomatch x
  | cons A E ih =>
    refine (unpack_pair E (capture E (Ren.wk.comp ρ)).tm (.var (ρ .z))).trans ?_
    intro _ x
    cases x with
    | z => exact .refl _
    | s j => exact ih _ j

variable {M : Schema} {R : M.T} {Ξ : Ctx M.sig} {k : M.Kind} {E : Ctx M.sig}

private theorem dispatch_inject (v : Tm M.sig .pure Ξ (.prod (frame E) (M.arg k))) :
    ∀ {s : List (M.Kind × List M.T)} (i : At s (k, E))
      (b : ∀ {l F}, At s (l, F) → Body M R (M.arg l :: F)) {Φ : Ctx M.sig} (σ : Subst Φ Ξ),
      Eqv ((dispatch s b).subst (σ.cons (inject i v)))
        ((b i).step.subst (unpack (S := M.sig) (M.arg k :: E) v))
  | _, .here, b, _, σ => by
    rw [dispatch, inject, Tm.subst]
    erw [Tm.subst, Subst.cons, Tm.up]
    refine (Eqv.case_beta_l_pure v _ _).trans ?_
    erw [Tm.subst_lift_subst₁, Tm.subst_subst, unpack_subst, Tm.subst, Subst.cons, Tm.up_pure]
  | _, .there i, b, _, σ => by
    rw [dispatch, inject, Tm.subst]
    erw [Tm.subst, Subst.cons, Tm.up]
    refine (Eqv.case_beta_r_pure (inject i v) _ _).trans ?_
    erw [Tm.subst_lift_subst₁]
    exact dispatch_inject v i (fun j => b (.there j)) _

theorem dispatch_beta {Γ Φ : Ctx M.sig} (P : Program M Γ R)
    (i : M.Site k E) (ρ : Ren E Ξ) (a : Tm M.sig .pure Ξ (M.arg k)) (σ : Subst Φ Ξ) :
    Eqv ((dispatch M.sites P.block).subst (σ.cons (inject i (.pair (capture E ρ).tm a))))
      ((P.block i).step.subst ((Subst.ofRen ρ).cons a)) :=
  (dispatch_inject _ i P.block σ).trans (Eqv.subst_congr_right _
    ((unpack_pair E _ a).trans ((unpack_capture E ρ).cons (.refl _))))

end SSA.Closure.Proofs
