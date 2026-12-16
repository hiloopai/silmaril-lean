module

public import Silmaril.SSA.LexEquations.Substitution.Defs

/-! New substitution and rewriting proofs for the annotated lexical calculus. -/

public section

namespace SSA.LexEquations.Proofs

variable {S : Sig} {Γ Δ Θ L K : Ctx S} {A B : S.Ty} {ε e : Eff} {F : Fragment}
  {γ : Bounds Γ} {δ : Bounds Δ} {σ θ : Images γ Δ}

private theorem lift_bounds {ρ : Ren Γ Δ} (h : ∀ ⦃B : S.Ty⦄ (x : Var Γ B), δ (ρ x) = γ x) :
    ∀ ⦃B : S.Ty⦄ (x : Var (A :: Γ) B), δ.lift (ρ.lift x) = γ.lift x
  | _, .z => rfl
  | _, .s x => h x

theorem scoped_ren {a : Tm S ε Γ A} (ha : Scoped γ a) (ρ : Ren Γ Δ)
    (h : ∀ ⦃B : S.Ty⦄ (x : Var Γ B), δ (ρ x) = γ x) : Scoped δ (a.ren ρ) := by
  induction a generalizing Δ with
  | var x => simpa only [Tm.ren, Scoped, h] using ha
  | unit => trivial
  | pop _ _ ih | eop _ _ ih | inl _ ih | inr _ ih | abort _ ih => exact ih ha ρ h
  | let_ _ _ ih ik | iter _ _ ih ik => exact ⟨ih ha.1 ρ h, ik ha.2 _ (lift_bounds h)⟩
  | pair _ _ ih ik => exact ⟨ih ha.1 ρ h, ik ha.2 ρ h⟩
  | letpair _ _ ih ik => exact ⟨ih ha.1 ρ h, ik ha.2 _ (lift_bounds (lift_bounds h))⟩
  | case _ _ _ ih il ir =>
    exact ⟨ih ha.1 ρ h, il ha.2.1 _ (lift_bounds h), ir ha.2.2 _ (lift_bounds h)⟩

theorem lift_typed (h : σ.Typed δ) : (σ.lift (A := A)).Typed δ.lift := by
  intro B x
  cases x with
  | z => exact Or.inl rfl
  | s x => exact scoped_ren (h x) Ren.wk (fun _ _ => rfl)

private theorem scoped_imp (a : Tm S ε Γ A) (he : ε = .imp) (γ : Bounds Γ) : Scoped γ a := by
  induction a <;> simp_all [Scoped]

private theorem scoped_promote {a : Tm S ε Γ A} (h : Scoped γ a) (he : ε = .pure ∨ e = .imp) :
    Scoped γ (promote a he) := by
  cases e with
  | imp => exact scoped_imp _ rfl _
  | pure =>
    obtain rfl | h' := he
    · simpa only [promote, Tm.up_pure] using h
    · cases h'

theorem term_typed (h : σ.Typed δ) (a : Tm S ε Γ A) (ha : Scoped γ a) :
    Scoped δ (σ.term a ha) := by
  induction a generalizing Δ with
  | var x => exact scoped_promote (h x) ha
  | unit => trivial
  | pop _ _ ih | eop _ _ ih | inl _ ih | inr _ ih | abort _ ih => exact ih h ha
  | let_ _ _ ih ik | iter _ _ ih ik => exact ⟨ih h ha.1, ik (lift_typed h) ha.2⟩
  | pair _ _ ih ik => exact ⟨ih h ha.1, ik h ha.2⟩
  | letpair _ _ ih ik => exact ⟨ih h ha.1, ik (lift_typed (lift_typed h)) ha.2⟩
  | case _ _ _ ih il ir =>
    exact ⟨ih h ha.1, il (lift_typed h) ha.2.1, ir (lift_typed h) ha.2.2⟩

theorem region_typed (h : σ.Typed δ) (r : Rgn S Γ L) (hr : ScopedRegion γ r) :
    ScopedRegion δ (σ.region r hr) := by
  induction r generalizing Δ with
  | br => exact term_typed h _ hr
  | let_ _ _ ih => exact ⟨term_typed h _ hr.1, ih (lift_typed h) hr.2⟩
  | letpair _ _ ih => exact ⟨term_typed h _ hr.1, ih (lift_typed (lift_typed h)) hr.2⟩
  | case _ _ _ il ir =>
    exact ⟨term_typed h _ hr.1, il (lift_typed h) hr.2.1, ir (lift_typed h) hr.2.2⟩
  | wh _ _ _ ih iw => exact ⟨ih h hr.1, fun _ x => iw x (lift_typed h) (hr.2 x)⟩

theorem lift_agree (h : Images.Agree F σ θ) : Images.Agree F (σ.lift (A := A)) θ.lift := by
  intro B x
  cases x with
  | z => exact .refl _ (Fragment.fits_up F _)
  | s x =>
    change ExprEq F (widen (σ x).wk) (widen (θ x).wk)
    simpa only [Tm.wk, widen_ren] using (h x).ren (Ren.wk (A := A))

private theorem widen_promote (v : Tm S ε Γ A) (h : ε = .pure ∨ e = .imp) :
    widen (promote v h) = widen v := by
  cases ε <;> cases e <;> simp_all [widen, promote]
  cases h <;> contradiction

theorem fits_widen (F : Fragment) (a : Tm S ε Γ A) : F.fits (widen a) ↔ F.fits a := by
  cases ε with
  | pure => simpa only [widen, Tm.up_pure] using
      iff_of_true (Fragment.fits_up (ε := .imp) F a) (Fragment.fits_up (ε := .pure) F a)
  | imp => rfl

theorem term_congr (h : Images.Agree F σ θ) (a : Tm S ε Γ A) (ha : Scoped γ a)
    (hf : F.fits a) : ExprEq F (widen (σ.term a ha)) (widen (θ.term a ha)) := by
  induction a generalizing Δ with
  | var x =>
    change ExprEq F (widen (promote (σ x) ha)) (widen (promote (θ x) ha))
    rw [widen_promote (σ x) ha, widen_promote (θ x) ha]
    exact h x
  | @unit ε => cases ε <;> simp only [Images.term, widen, Tm.up] <;> exact .refl _ trivial
  | @pop ε _ p _ ih =>
    have k := ExprEq.pop_congr p (ih h ha hf)
    cases ε <;> simpa only [Images.term, widen, Tm.up] using k
  | eop f _ ih => exact ExprEq.eop_congr f hf.1 (ih h ha hf.2)
  | @let_ ε _ _ _ _ _ ih ik =>
    have k := ExprEq.let_congr (ih h ha.1 hf.1) (ik (lift_agree h) ha.2 hf.2)
    cases ε <;> simpa only [Images.term, widen, Tm.up] using k
  | @pair ε _ _ _ _ _ ih ik =>
    have k := ExprEq.pair_congr (ih h ha.1 hf.1) (ik h ha.2 hf.2)
    cases ε <;> simpa only [Images.term, widen, Tm.up] using k
  | @letpair ε _ _ _ _ _ _ ih ik =>
    have k := ExprEq.letpair_congr (ih h ha.1 hf.1) (ik (lift_agree (lift_agree h)) ha.2 hf.2)
    cases ε <;> simpa only [Images.term, widen, Tm.up] using k
  | @inl ε _ _ B _ ih =>
    have k := ExprEq.inl_congr (B := B) (ih h ha hf)
    cases ε <;> simpa only [Images.term, widen, Tm.up] using k
  | @inr ε _ A _ _ ih =>
    have k := ExprEq.inr_congr (A := A) (ih h ha hf)
    cases ε <;> simpa only [Images.term, widen, Tm.up] using k
  | @case ε _ _ _ _ _ _ _ ih il ir =>
    have k := ExprEq.case_congr (ih h ha.1 hf.1)
      (il (lift_agree h) ha.2.1 hf.2.1) (ir (lift_agree h) ha.2.2 hf.2.2)
    cases ε <;> simpa only [Images.term, widen, Tm.up] using k
  | @abort ε _ A _ ih =>
    have k := ExprEq.abort_congr (A := A) (ih h ha hf)
    cases ε <;> simpa only [Images.term, widen, Tm.up] using k
  | iter _ _ ih ik =>
    change F = .iter at hf
    subst F
    exact .iter_congr rfl (ih h ha.1 (Fragment.fits_iter _))
      (ik (lift_agree h) ha.2 (Fragment.fits_iter _))

theorem region_congr (h : Images.Agree .paper σ θ) (r : Rgn S Γ L) (hr : ScopedRegion γ r)
    (hf : IsPaper r) : RegionEq (σ.region r hr) (θ.region r hr) := by
  induction r generalizing Δ with
  | br x a =>
    exact RegionEq.br_congr x (term_congr h a hr ((fits_widen _ _).1 (Fragment.fits_up _ a)))
  | let_ a _ ih =>
    exact .let_congr (term_congr h a hr.1 ((fits_widen _ _).1 hf.1))
      (ih (lift_agree h) hr.2 hf.2)
  | letpair a _ ih =>
    exact .letpair_congr (term_congr h a hr.1 ((fits_widen _ _).1 hf.1))
      (ih (lift_agree (lift_agree h)) hr.2 hf.2)
  | case a _ _ il ir =>
    exact .case_congr (term_congr h a hr.1 ((fits_widen _ _).1 hf.1))
      (il (lift_agree h) hr.2.1 hf.2.1) (ir (lift_agree h) hr.2.2 hf.2.2)
  | wh _ _ _ ih iw =>
    exact .wh_congr (ih h hr.1 hf.1) (fun _ x => iw x (lift_agree h) (hr.2 x) (hf.2 x))

theorem region_iter_congr (h : Images.Agree .iter σ θ) (r : Rgn S Γ L) (hr : ScopedRegion γ r) :
    Rgn.Eqv (σ.region r hr) (θ.region r hr) := by
  induction r generalizing Δ with
  | br x a => exact inherited_br x (term_congr h a hr (Fragment.fits_iter _)).sound
  | let_ a _ ih =>
    exact inherited_let (term_congr h a hr.1 (Fragment.fits_iter _)).sound
      (ih (lift_agree h) hr.2)
  | letpair a _ ih =>
    exact inherited_letpair (term_congr h a hr.1 (Fragment.fits_iter _)).sound
      (ih (lift_agree (lift_agree h)) hr.2)
  | case a _ _ il ir =>
    exact inherited_case (term_congr h a hr.1 (Fragment.fits_iter _)).sound
      (il (lift_agree h) hr.2.1) (ir (lift_agree h) hr.2.2)
  | wh _ _ _ ih iw =>
    exact Rgn.Eqv.wh_congr (ih h hr.1) (fun _ x => iw x (lift_agree h) (hr.2 x))

private theorem lift_values : (Bounds.values Γ).lift (A := A) = Bounds.values (A :: Γ) := by
  funext B x
  cases x <;> rfl

theorem scoped_values (a : Tm S ε Γ A) : Scoped (Bounds.values Γ) a := by
  induction a <;> simp_all [Scoped, lift_values, Bounds.values]

theorem region_values (r : Rgn S Γ L) : ScopedRegion (Bounds.values Γ) r := by
  induction r <;> simp_all [ScopedRegion, lift_values, scoped_values]

private theorem promote_up (v : Tm S .pure Γ A) (h : ε = .pure ∨ e = .imp) :
    promote (v.up (ε := ε)) h = v.up := by
  cases ε <;> cases e <;> simp_all [promote]
  cases h <;> contradiction

private theorem ofSubst_lift (τ : Subst Γ Δ) :
    (Images.ofSubst γ τ).lift (A := A) = Images.ofSubst γ.lift τ.lift := by
  funext B x
  cases x with
  | z => exact (Tm.up_pure _).symm
  | s x => exact (Tm.up_ren _ _).symm

theorem term_ofSubst (τ : Subst Γ Δ) (a : Tm S ε Γ A) (h : Scoped γ a) :
    (Images.ofSubst γ τ).term a h = a.subst τ := by
  induction a generalizing Δ
  case var x => exact promote_up (τ x) h
  all_goals simp only [Scoped] at h
  all_goals simp_all only [Images.term, ofSubst_lift, Tm.subst]

theorem region_ofSubst (τ : Subst Γ Δ) (r : Rgn S Γ L) (h : ScopedRegion γ r) :
    (Images.ofSubst γ τ).region r h = r.subst τ := by
  induction r generalizing Δ <;>
    simp only [ScopedRegion] at h <;> simp_all only [Images.region, ofSubst_lift, term_ofSubst, Rgn.subst]

end SSA.LexEquations.Proofs
