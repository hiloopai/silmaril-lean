module

public import Silmaril.SSA.LexicalReflection.Quotation.Thms

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations

variable {S : Sig} {Γ Δ L : Ctx S} {A B C : S.Ty} {ε : Eff}

private def send (a : Tm S ε Γ A) : Rgn S Γ [A] := .let_ a (ret (.var .z))

private theorem send_congr {a b : Tm S .imp Γ A} (h : ExprEq .paper a b) :
    RegionEq (send a) (send b) :=
  .let_congr h (.refl _ trivial)

private theorem value_send (v : Tm S .pure Γ A) :
    RegionEq (ret v) (send (v.up (ε := .imp))) := by
  have e := RegionEq.beta v (r := ret (.var .z)) trivial
  simp only [ret, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure] at e
  exact e.symm.trans (.let_congr (.refl _ (Fragment.fits_up _ v)) (.refl _ trivial))

private theorem send_bind (a : Tm S ε Γ A) (k : Rgn S (A :: Γ) L) :
    bindR (send a) k = .let_ a k := by rw [send, bind_let, ret_bind, wk_var]

private theorem compose_send {r : Rgn S Γ [A]} {s : Rgn S (A :: Γ) [B]}
    {a : Tm S .imp Γ A} {b : Tm S .imp (A :: Γ) B}
    (h : RegionEq r (send a)) (k : RegionEq s (send b)) :
    RegionEq (bindR r s) (send (.let_ a b)) := by
  refine (bind_congr h k).trans ?_
  rw [send_bind]
  exact (RegionEq.step (.let_let a b (ret (.var .z)))
    ⟨⟨h.endpoints.2.1, k.endpoints.2.1⟩, trivial⟩ ⟨h.endpoints.2.1, k.endpoints.2⟩).symm

private theorem atomic {v : Tm S .pure Γ A} {b : Tm S .imp Γ A} (e : v.up = b) :
    RegionEq (ret v) (send b) := e ▸ value_send v

private theorem quote_send (a : Tm S ε Γ A) (ha : Fragment.paper.fits a)
    (e : ε = .imp) : RegionEq (quote a) (send a) := by
  induction a with
  | var x => cases e; exact atomic (by simp only [Tm.up])
  | unit => cases e; exact atomic (by simp only [Tm.up])
  | pop p a ih =>
    cases e
    refine RegionEq.trans ?_ (send_congr (ExprEq.pop_bind p a ha)).symm
    refine compose_send (ih ha rfl) ?_
    exact atomic (by simp only [Tm.up])
  | eop f a ih =>
    exact (compose_send (ih ha.2 rfl) (.refl (send (.eop f (.var .z))) ⟨⟨ha.1, trivial⟩, trivial⟩)).trans
      (send_congr (ExprEq.eop_bind f a ha.1 ha.2)).symm
  | let_ _ _ ia ib => cases e; exact compose_send (ia ha.1 rfl) (ib ha.2 rfl)
  | inl a ih =>
    cases e
    refine RegionEq.trans ?_ (send_congr (ExprEq.inl_bind a ha)).symm
    refine compose_send (ih ha rfl) ?_
    exact atomic (by simp only [Tm.up])
  | inr a ih =>
    cases e
    refine RegionEq.trans ?_ (send_congr (ExprEq.inr_bind a ha)).symm
    refine compose_send (ih ha rfl) ?_
    exact atomic (by simp only [Tm.up])
  | abort a ih =>
    cases e
    refine RegionEq.trans ?_ (send_congr (ExprEq.abort_bind a ha)).symm
    refine compose_send (ih ha rfl) ?_
    exact atomic (by simp only [Tm.up])
  | pair a b ia ib =>
    cases e
    refine RegionEq.trans ?_ (send_congr (ExprEq.pair_bind a b ha.1 ha.2)).symm
    refine compose_send (ia ha.1 rfl) (compose_send ((ib ha.2 rfl).ren Ren.wk) ?_)
    exact atomic (by simp only [Tm.up])
  | letpair a b ia ib =>
    cases e
    have hb := ib ha.2 rfl
    refine (bind_congr (ia ha.1 rfl) (RegionEq.letpair_congr (a := .var (ε := .pure) .z)
      (b := .var (ε := .imp) .z) (by simp only [widen, Tm.up]; exact .refl _ trivial) (hb.ren Ren.wk.lift.lift))).trans ?_
    rw [send_bind]
    have h := RegionEq.step (RegionRule.letpair_bind a (send b))
      ⟨ha.1, hb.endpoints.2⟩ ⟨ha.1, trivial, hb.endpoints.2.ren _⟩
    exact h.symm.trans (RegionEq.step (.let_letpair a b (ret (.var .z)))
      ⟨ha, trivial⟩ h.endpoints.1).symm
  | case a b c ia ib ic =>
    cases e
    have hb := ib ha.2.1 rfl
    have hc := ic ha.2.2 rfl
    refine (bind_congr (ia ha.1 rfl) (RegionEq.case_congr (a := .var (ε := .pure) .z)
      (b := .var (ε := .imp) .z) (by simp only [widen, Tm.up]; exact .refl _ trivial) (hb.ren Ren.wk.lift)
      (hc.ren Ren.wk.lift))).trans ?_
    rw [send_bind]
    have h := RegionEq.step (RegionRule.case_bind a (send b) (send c))
      ⟨ha.1, hb.endpoints.2, hc.endpoints.2⟩
      ⟨ha.1, trivial, hb.endpoints.2.ren _, hc.endpoints.2.ren _⟩
    exact h.symm.trans (RegionEq.step (.let_case a b c (ret (.var .z)))
      ⟨ha, trivial⟩ h.endpoints.1).symm
  | iter => cases ha

/-- Quoting a pure computation amounts to returning its value. -/
theorem quote_pure (v : Tm S .pure Γ A) : RegionEq (quote v) (ret v) := by
  rw [← quote_up (ε := .imp) v]
  exact (quote_send v.up (Fragment.fits_up _ _) rfl).trans (value_send v).symm

/-- A loop-free expression can be bound directly, without quotation. -/
theorem quote_bind (a : Tm S ε Γ A) (k : Rgn S (A :: Γ) L)
    (ha : Fragment.paper.fits (widen a)) (hk : IsPaper k) :
    RegionEq (bindR (quote a) k) (.let_ a k) := by
  cases ε with
  | pure =>
    refine (bind_congr (quote_pure a) (.refl _ hk)).trans ?_
    exact (RegionEq.beta a hk).symm
  | imp =>
    simpa only [send_bind] using bind_congr (quote_send a ha rfl) (.refl k hk)

private theorem wk₀ (r : Rgn S Γ L) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := A))).subst σ.lift = (r.subst σ).ren Ren.wk := by
  simp only [ren_subst, subst_ren, Subst.renL_wk_lift]

private theorem wk₂ (r : Rgn S (B :: A :: Γ) L) (σ : Subst Γ Δ) :
    (r.ren (Ren.wk (A := C)).lift.lift).subst σ.lift.lift.lift =
      (r.subst σ.lift.lift).ren Ren.wk.lift.lift := by
  simp only [ren_subst, subst_ren, ← Subst.lift_renL, ← Subst.lift_renR, Subst.renL_wk_lift]

/-- Quotation commutes with value substitution up to the paper equations. -/
theorem quote_subst (a : Tm S ε Γ A) (σ : Subst Γ Δ) :
    RegionEq (quote (a.subst σ)) ((quote a).subst σ) := by
  induction a generalizing Δ with
  | var x =>
    simp only [quote, ret, Tm.subst, Rgn.subst, Tm.up_pure, quote_up]
    exact quote_pure _
  | unit => exact .refl _ trivial
  | let_ _ _ ia ib =>
    simp only [Tm.subst, quote, bind_subst]
    exact bind_congr (ia σ) (ib σ.lift)
  | pop _ _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [Tm.subst, quote, bind_subst, ret, Rgn.subst, Subst.lift, Tm.up]
    exact bind_congr (ih σ) (.refl _ trivial)
  | eop _ _ ih =>
    simp only [Tm.subst, quote, bind_subst, ret, Rgn.subst, Subst.lift, Tm.up]
    exact bind_congr (ih σ) (.refl _ ⟨⟨(by intro h; cases h), trivial⟩, trivial⟩)
  | pair _ _ ia ib =>
    simp only [Tm.subst, quote, bind_subst, wk₀, ret, Rgn.subst, Subst.lift, Tm.up, Tm.ren, Ren.wk]
    exact bind_congr (ia σ) (bind_congr ((ib σ).ren Ren.wk) (.refl _ trivial))
  | letpair _ _ ia ib =>
    simp only [Tm.subst, quote, bind_subst, wk₂, Rgn.subst, Subst.lift, Tm.up]
    exact bind_congr (ia σ) (.letpair_congr (.refl _ (Fragment.fits_up _ _)) ((ib _).ren _))
  | case _ _ _ ia il ir =>
    simp only [Tm.subst, quote, bind_subst, wk_subst, Rgn.subst, Subst.lift, Tm.up]
    exact bind_congr (ia σ) (.case_congr (.refl _ (Fragment.fits_up _ _)) ((il _).ren _) ((ir _).ren _))
  | iter _ _ ia ib =>
    simp only [Tm.subst, quote, loop_subst, bind_subst, route, Rgn.subst, Subst.lift, Tm.up]
    exact loop_congr (ia σ) (bind_congr (ib _) (.refl _ (route_paper _ _)))

end SSA.LexicalReflection.Proofs
