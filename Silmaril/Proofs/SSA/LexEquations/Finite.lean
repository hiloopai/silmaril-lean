module

public import Silmaril.SSA.LexEquations.Finite.Defs

/-! New proofs by constructor cases on the free inputs. The strong η arguments
follow Neel Krishnaswami's `lean/SSA/Iter/Derived.lean` in *ssa-v2*. -/

public section

namespace SSA.LexEquations.Proofs

open Tm

variable {S : Sig} {Γ Δ L : Ctx S} {A B C : S.Ty}

private theorem finite_cons [IsEmpty S.Base] (A : S.Ty) (h : FiniteCtx Γ) : FiniteCtx (A :: Γ) := by
  induction A generalizing Γ with
  | base a => exact (IsEmpty.false a).elim
  | zero => exact .zero
  | unit => exact .unit h
  | prod _ _ i j => exact .prod (j (i h))
  | sum _ _ i j => exact .sum (i h) (j h)

theorem finite_ctx [IsEmpty S.Base] (Γ : Ctx S) : FiniteCtx Γ := by
  induction Γ with
  | nil => exact .nil
  | cons a _ ih => exact finite_cons a ih

private theorem variable_substitution :
    (Subst.ofRen (Ren.wk (Γ := Γ) (A := A)).lift).comp ((Subst.id _).cons (.var .z)) =
      Subst.id (A :: Γ) := by
  funext D x
  cases x <;> simp only [Subst.comp, Subst.ofRen, Ren.wk, Ren.lift, Subst.cons,
    Subst.id, Tm.subst, Tm.up_pure]

private theorem unit_substitution :
    (Subst.ofRen (Ren.wk (Γ := Γ) (A := .unit)).lift).comp ((Subst.id _).cons .unit) =
      ((Subst.id Γ).cons .unit).comp (Subst.ofRen Ren.wk) := by
  funext D x
  cases x <;> simp only [Subst.comp, Subst.ofRen, Ren.wk, Ren.lift, Subst.cons,
    Subst.id, Tm.subst, Tm.up_pure]

private theorem pair_substitution :
    ((Subst.ofRen (Ren.wk (Γ := Γ) (A := .prod A B)).lift).comp
      (Subst.ofRen ((Ren.wk (A := A)).comp (Ren.wk (A := B))).lift)).comp
        ((Subst.id _).cons (.pair (.var (.s .z)) (.var .z))) =
      Subst.pair.comp (Subst.ofRen Ren.wk.lift.lift) := by
  funext D x
  cases x <;> simp only [Subst.pair, Subst.wk₂, Subst.comp, Subst.ofRen, Ren.comp, Ren.wk,
    Ren.lift, Subst.cons, Subst.id, Tm.subst, Tm.up_pure]

private theorem tag_substitution (v : Tm S .pure (A :: Γ) B) :
    ((Subst.ofRen (Ren.wk (A := B)).lift).comp (Subst.ofRen (Ren.wk (A := A)).lift)).comp
      ((Subst.id _).cons v.wk₁) = (Subst.wk.cons v).comp (Subst.ofRen Ren.wk.lift) := by
  funext D x
  cases x <;> simp only [Subst.wk, Subst.comp, Subst.ofRen, Ren.wk, Ren.lift, Subst.cons,
    Subst.id, Tm.subst, Tm.up_pure, Tm.subst_ofRen, Tm.ren]

private theorem region_expand {r : Rgn S (A :: Γ) L} (hr : IsPaper r)
    (v : Tm S .pure (A :: Γ) A) (hv : ValueEq (.var .z) v) :
    RegionEq r (.let_ v (r.ren Ren.wk.lift)) := by
  have h := RegionEq.let_congr (a := .var (ε := .pure) .z) (b := v) hv.weaken
    (.refl (r.ren Ren.wk.lift) (hr.ren _))
  have k := RegionEq.step (.let_beta _ _) h.endpoints.1 ((hr.ren _).subst _)
  simp only [Rgn.subst₁, ← region_subst_ofRen, region_subst_comp, variable_substitution,
    region_subst_id] at k
  rw [region_subst_ofRen] at k
  exact k.symm.trans h

private theorem variable_unit : ValueEq (.var .z : Tm S .pure (.unit :: Γ) .unit) .unit :=
  .step (.terminal _ _) (Fragment.fits_up _ _) (Fragment.fits_up _ _)

private theorem variable_pair :
    ValueEq (.var .z : Tm S .pure (.prod A B :: Γ) (.prod A B))
      (.letpair (.var .z) (.pair (.var (.s .z)) (.var .z))) := by
  apply ExprEq.symm
  refine .step ?_ (Fragment.fits_up _ _) (Fragment.fits_up _ _)
  simp only [Tm.up]
  exact .pair_eta _

private theorem variable_sum :
    ValueEq (.var .z : Tm S .pure (.sum A B :: Γ) (.sum A B))
      (.case (.var .z) (.inl (.var .z)) (.inr (.var .z))) := by
  apply ExprEq.symm
  refine .step ?_ (Fragment.fits_up _ _) (Fragment.fits_up _ _)
  simp only [Tm.up]
  exact .case_eta _

private theorem beta_region (v : Tm S .pure Γ A) {r : Rgn S (A :: Γ) L} (h : IsPaper r) :
    RegionEq (.let_ v r) (r.subst₁ v) :=
  .step (.let_beta _ _) ⟨Fragment.fits_up _ v, h⟩ (h.subst _)

theorem region_unit {r : Rgn S (.unit :: Γ) L} (hr : IsPaper r) :
    RegionEq r ((r.subst₁ .unit).ren Ren.wk) := by
  have h := (region_expand hr _ variable_unit).trans (beta_region _ (hr.ren _))
  simpa only [Rgn.subst₁, ← region_subst_ofRen, region_subst_comp, unit_substitution] using h

theorem region_pair {r : Rgn S (.prod A B :: Γ) L} (hr : IsPaper r) :
    RegionEq r (.letpair (.var (ε := .pure) .z) ((r.subst Subst.pair).ren Ren.wk.lift.lift)) := by
  have h := region_expand hr _ variable_pair
  have e := RegionEq.step (.let_letpair _ _ _) h.endpoints.2
    ⟨Fragment.fits_up _ _, Fragment.fits_up _ _, (hr.ren _).ren _⟩
  refine h.trans (e.trans (.letpair_congr (.refl _ (Fragment.fits_up _ _)) ?_))
  have k := beta_region (pair (var (.s .z)) (var .z))
    ((hr.ren (Ren.wk (A := .prod A B)).lift).ren ((Ren.wk (A := A)).comp (Ren.wk (A := B))).lift)
  simpa only [Rgn.subst₁, ← region_subst_ofRen, region_subst_comp, pair_substitution] using k

private theorem region_tag {r : Rgn S (B :: Γ) L} (hr : IsPaper r) (v : Tm S .pure (A :: Γ) B) :
    RegionEq (.let_ v.wk₁ ((r.ren (Ren.wk (A := B)).lift).ren Ren.wk.lift))
      ((r.subst (Subst.wk.cons v)).ren Ren.wk.lift) := by
  have k := beta_region v.wk₁ ((hr.ren (Ren.wk (A := B)).lift).ren (Ren.wk (A := A)).lift)
  simpa only [Rgn.subst₁, ← region_subst_ofRen, region_subst_comp, tag_substitution] using k

theorem region_sum {r : Rgn S (.sum A B :: Γ) L} (hr : IsPaper r) :
    RegionEq r (.case (.var (ε := .pure) .z)
      ((r.subst (Subst.wk.cons (.inl (.var .z)))).ren Ren.wk.lift)
      ((r.subst (Subst.wk.cons (.inr (.var .z)))).ren Ren.wk.lift)) := by
  have h := region_expand hr _ variable_sum
  have e := RegionEq.step (.let_case _ _ _ _) h.endpoints.2
    ⟨Fragment.fits_up _ _, ⟨Fragment.fits_up _ _, (hr.ren _).ren _⟩,
      Fragment.fits_up _ _, (hr.ren _).ren _⟩
  exact h.trans (e.trans (.case_congr (.refl _ (Fragment.fits_up _ _))
    (region_tag hr (.inl (.var .z))) (region_tag hr (.inr (.var .z)))))

private theorem region_test {r s : Rgn S Γ L}
    (test : ∀ σ : Subst Γ [], RegionEq (r.subst σ) (s.subst σ)) (τ : Subst Γ Δ) (σ : Subst Δ []) :
    RegionEq ((r.subst τ).subst σ) ((s.subst τ).subst σ) := by
  simpa only [region_subst_comp] using test (τ.comp σ)

theorem region_ext (hc : FiniteCtx Γ) {r s : Rgn S Γ L} (hr : IsPaper r) (hs : IsPaper s)
    (test : ∀ σ : Subst Γ [], RegionEq (r.subst σ) (s.subst σ)) : RegionEq r s := by
  induction hc with
  | nil => simpa only [region_subst_id] using test (Subst.id [])
  | zero => exact .step (.initial .z _ _) hr hs
  | unit _ ih =>
    have eq := ih (hr.subst _) (hs.subst _) (region_test test ((Subst.id _).cons .unit))
    exact (region_unit hr).trans ((eq.ren _).trans (region_unit hs).symm)
  | prod _ ih =>
    have eq := ih (hr.subst _) (hs.subst _) (region_test test Subst.pair)
    refine (region_pair hr).trans (RegionEq.trans ?_ (region_pair hs).symm)
    exact .letpair_congr (.refl _ (Fragment.fits_up _ _)) (eq.ren _)
  | sum _ _ il ir =>
    have l := il (hr.subst _) (hs.subst _) (region_test test (Subst.wk.cons (.inl (.var .z))))
    have k := ir (hr.subst _) (hs.subst _) (region_test test (Subst.wk.cons (.inr (.var .z))))
    refine (region_sum hr).trans (RegionEq.trans ?_ (region_sum hs).symm)
    exact .case_congr (.refl _ (Fragment.fits_up _ _)) (l.ren _) (k.ren _)

theorem tree_subst {r : Rgn S Γ L} (h : PureTree r) (σ : Subst Γ Δ) : PureTree (r.subst σ) := by
  induction h generalizing Δ with
  | br => exact .br _ _
  | let_ _ _ ih => exact .let_ _ (ih _)
  | letpair _ _ ih => exact .letpair _ (ih _)
  | case _ _ _ il ir => exact .case _ (il _) (ir _)

theorem finite_tree_iff [IsEmpty S.POp] (hc : FiniteCtx Γ) {r s : Rgn S Γ L}
    (hr : PureTree r) (hs : PureTree s) : Rgn.Eqv r s ↔ RegionEq r s := by
  refine ⟨fun h => region_ext hc hr.paper hs.paper fun σ => ?_, RegionEq.sound⟩
  exact (PureTree.closed_iff (tree_subst hr σ) (tree_subst hs σ)).mp (h.subst σ)

variable {F : Fragment}

private theorem from_value {v w : Tm S .pure Γ A} (h : ValueEq v w) :
    ExprEq F v.up w.up := by
  cases F with
  | value => exact h
  | paper => exact h.weaken
  | iter => exact .of_iter h.sound

private theorem expr_beta (v : Tm S .pure Γ A) {a : Tm S .imp (A :: Γ) B} (ha : F.fits a) :
    ExprEq F (let_ v.up a) (a.subst₁ v) :=
  .step (.let_beta _ _) ⟨Fragment.fits_up _ v, ha⟩ ((Fragment.fits_subst _ _ _).2 ha)

private theorem expr_expand {a : Tm S .imp (A :: Γ) B} (ha : F.fits a)
    (v : Tm S .pure (A :: Γ) A) (hv : ValueEq (.var .z) v) :
    ExprEq F a (let_ v.up a.wk₁) := by
  have hw : F.fits (a.wk₁ (C := A)) := (Fragment.fits_ren F _ _).2 ha
  have e := expr_beta (.var .z) hw
  rw [wk₁_subst₁_var] at e
  exact e.symm.trans (.let_congr (from_value hv) (.refl _ hw))

theorem expr_unit {a : Tm S .imp (.unit :: Γ) C} (ha : F.fits a) :
    ExprEq F a (a.subst₁ .unit).wk := by
  have h := (expr_expand ha _ variable_unit).trans (expr_beta _ ((Fragment.fits_ren F _ _).2 ha))
  simpa only [wk, wk₁, subst₁, ← Tm.subst_ofRen, Tm.subst_subst, unit_substitution] using h

theorem expr_pair {a : Tm S .imp (.prod A B :: Γ) C} (ha : F.fits a) :
    ExprEq F a (letpair (var .z) ((a.subst Subst.pair).ren Ren.wk.lift.lift)) := by
  have h := expr_expand ha _ variable_pair
  simp only [Tm.up] at h
  have e := ExprEq.step (.let_pair_assoc _ _ _) h.endpoints.2
    ⟨trivial, ⟨trivial, trivial⟩, (Fragment.fits_ren F _ _).2 h.endpoints.2.2⟩
  refine h.trans (e.trans (.letpair_congr (.refl _ trivial) ?_))
  have k := expr_beta (pair (var (.s .z)) (var .z)) e.endpoints.2.2.2
  simpa only [up, wk₁, wk₁₂, subst₁, ← Tm.subst_ofRen, Tm.subst_subst, pair_substitution] using k

private theorem expr_tag {a : Tm S .imp (B :: Γ) C} (ha : F.fits a) (v : Tm S .pure (A :: Γ) B) :
    ExprEq F (let_ (v.wk₁ (C := B)).up a.wk₁.wk₁) (a.substTop v).wk₁ := by
  have k := expr_beta (v.wk₁ (C := B)) (a := a.wk₁.wk₁)
    ((Fragment.fits_ren F _ _).2 ((Fragment.fits_ren F _ _).2 ha))
  rw [show (a.wk₁.wk₁).subst₁ (v.wk₁ (C := B)) = (a.substTop v).wk₁ by
    simp only [subst₁, substTop, wk₁, ← Tm.subst_ofRen, Tm.subst_subst]
    rw [Tm.subst_ofRen, tag_substitution]] at k
  exact k

theorem expr_sum {a : Tm S .imp (.sum A B :: Γ) C} (ha : F.fits a) :
    ExprEq F a (case (var .z) (a.substTop (inl (var .z))).wk₁
      (a.substTop (inr (var .z))).wk₁) := by
  have h := expr_expand ha _ variable_sum
  simp only [Tm.up] at h
  have e := ExprEq.step (.let_case _ _ _ _) h.endpoints.2
    ⟨trivial, ⟨trivial, (Fragment.fits_ren F _ _).2 h.endpoints.2.2⟩,
      trivial, (Fragment.fits_ren F _ _).2 h.endpoints.2.2⟩
  refine h.trans (e.trans (.case_congr (.refl _ trivial) ?_ ?_))
  · simpa only [wk₁, Tm.ren, Ren.lift, Tm.up] using expr_tag ha (inl (var .z))
  · simpa only [wk₁, Tm.ren, Ren.lift, Tm.up] using expr_tag ha (inr (var .z))

private theorem expr_test {a b : Tm S .imp Γ A}
    (test : ∀ σ : Subst Γ [], ExprEq F (a.subst σ) (b.subst σ)) (τ : Subst Γ Δ) (σ : Subst Δ []) :
    ExprEq F ((a.subst τ).subst σ) ((b.subst τ).subst σ) := by
  simpa only [Tm.subst_subst] using test (τ.comp σ)

theorem expr_ext (hc : FiniteCtx Γ) {a b : Tm S .imp Γ A} (ha : F.fits a) (hb : F.fits b)
    (test : ∀ σ : Subst Γ [], ExprEq F (a.subst σ) (b.subst σ)) : ExprEq F a b := by
  induction hc with
  | nil => simpa only [Tm.subst_id] using test (Subst.id [])
  | zero => exact .step (.initial .z _ _) ha hb
  | unit _ ih =>
    have eq := ih ((Fragment.fits_subst _ _ _).2 ha) ((Fragment.fits_subst _ _ _).2 hb)
      (expr_test test ((Subst.id _).cons .unit))
    exact (expr_unit ha).trans ((eq.ren _).trans (expr_unit hb).symm)
  | prod _ ih =>
    have eq := ih ((Fragment.fits_subst _ _ _).2 ha) ((Fragment.fits_subst _ _ _).2 hb)
      (expr_test test Subst.pair)
    refine (expr_pair ha).trans (ExprEq.trans ?_ (expr_pair hb).symm)
    exact .letpair_congr (.refl _ trivial) (eq.ren _)
  | sum _ _ il ir =>
    have l := il ((Fragment.fits_subst _ _ _).2 ha) ((Fragment.fits_subst _ _ _).2 hb)
      (expr_test test (Subst.wk.cons (.inl (.var .z))))
    have r := ir ((Fragment.fits_subst _ _ _).2 ha) ((Fragment.fits_subst _ _ _).2 hb)
      (expr_test test (Subst.wk.cons (.inr (.var .z))))
    refine (expr_sum ha).trans (ExprEq.trans ?_ (expr_sum hb).symm)
    exact .case_congr (.refl _ trivial) (l.ren _) (r.ren _)

theorem finite_value_iff [IsEmpty S.POp] (hc : FiniteCtx Γ) {v w : Tm S .pure Γ A} :
    Eqv v.up w.up ↔ ValueEq v w := by
  refine ⟨fun h => expr_ext hc (Fragment.fits_up _ v) (Fragment.fits_up _ w) fun σ => ?_, ExprEq.sound⟩
  have hs := h.subst σ
  rw [← Tm.up_subst, ← Tm.up_subst] at hs ⊢
  exact closed_reflection.mp hs

end SSA.LexEquations.Proofs
