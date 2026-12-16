module

public import Silmaril.SSA.LexEquations.Region.Defs

/-! Lift Neel Krishnaswami's generator proofs to derivations of (E3). -/

public section

namespace SSA.LexEquations.Proofs

open Rgn

variable {S : Sig} {Γ Δ L K : Ctx S} {A B : S.Ty} {ε δ : Eff} {r s : Rgn S Γ L}

theorem widen_ren (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    widen (a.ren ρ) = (widen a).ren ρ := by
  cases ε with
  | pure => exact Tm.up_ren _ _
  | imp => rfl

theorem C_widen (a : Tm S ε Γ A) {M : S.LTy} (k : Reg S (A :: Γ) M) :
    (widen a).C k = a.C k := by
  cases ε with
  | pure => exact Tm.Cren_up _ _ _
  | imp => rfl

theorem C_congr {a : Tm S ε Γ A} {b : Tm S δ Γ A} (h : SSA.Eqv (widen a) (widen b))
    {M : S.LTy} (k : Reg S (A :: Γ) M) : LEqv (a.C k) (b.C k) := by
  simpa only [C_widen] using Tm.C_eqv h k

theorem let_congr {a : Tm S ε Γ A} {b : Tm S δ Γ A} {r s : Rgn S (A :: Γ) L}
    (h : SSA.Eqv (widen a) (widen b)) (k : Rgn.Eqv r s) : Rgn.Eqv (let_ a r) (let_ b s) :=
  Rgn.Eqv.trans (r' := let_ b r) (C_congr h _) (Rgn.Eqv.let_congr b k)

theorem letpair_congr {a : Tm S ε Γ (.prod A B)} {b : Tm S δ Γ (.prod A B)}
    {r s : Rgn S (B :: A :: Γ) L} (h : SSA.Eqv (widen a) (widen b)) (k : Rgn.Eqv r s) :
    Rgn.Eqv (letpair a r) (letpair b s) :=
  Rgn.Eqv.trans (r' := letpair b r) (C_congr h _) (Rgn.Eqv.letpair_congr b k)

theorem case_congr {a : Tm S ε Γ (.sum A B)} {b : Tm S δ Γ (.sum A B)}
    {l l' : Rgn S (A :: Γ) L} {r r' : Rgn S (B :: Γ) L}
    (h : SSA.Eqv (widen a) (widen b)) (hl : Rgn.Eqv l l') (hr : Rgn.Eqv r r') :
    Rgn.Eqv (case a l r) (case b l' r') :=
  Rgn.Eqv.trans (r' := case b l r) (C_congr h _) (Rgn.Eqv.case_congr b hl hr)

theorem br_congr (x : Var L A) {a b : Tm S .pure Γ A}
    (h : SSA.Eqv a.up b.up) : Rgn.Eqv (br x a) (br x b) := by
  let k : Rgn S (A :: Γ) L := br x (.var .z)
  have e := (Rgn.let_beta a k).symm.trans
    ((let_congr (a := a) (b := b) h (.refl k)).trans (Rgn.let_beta b k))
  simpa only [k, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure] using e

theorem region_rule_sound (h : RegionRule r s) : Rgn.Eqv r s := by
  cases h with
  | initial x => exact Rgn.initial x _ _
  | let_beta => exact Rgn.let_beta _ _
  | let_let => exact Rgn.let_let _ _ _
  | let_op => exact Rgn.let_op _ _ _
  | @let_pop ε p a r =>
    refine Rgn.Eqv.trans ?_ (Rgn.let_let a (.pop p (.var .z)) r)
    apply let_congr _ (.refl r)
    cases ε <;> simp only [widen, Tm.up] <;> exact .pop_bind _ _
  | @let_abort _ ε a r =>
    refine Rgn.Eqv.trans ?_ (Rgn.let_let a (.abort (.var .z)) r)
    apply let_congr _ (.refl r)
    cases ε <;> simp only [widen, Tm.up] <;> exact .abort_bind _
  | let_letpair => exact Rgn.let_letpair _ _ _
  | let_case => exact Rgn.let_case _ _ _ _
  | letpair_pair => exact Rgn.letpair_pair _ _ _
  | letpair_bind => exact Rgn.letpair_bind _ _
  | case_inl => exact Rgn.case_inl _ _ _
  | case_inr => exact Rgn.case_inr _ _ _
  | case_bind => exact Rgn.case_bind _ _ _
  | cfg_beta₁ => exact Rgn.cfg_beta₁ _ _ _
  | cfg_beta₂ => exact Rgn.cfg_beta₂ _ _ _
  | cfg_eta => exact Rgn.cfg_eta _ _
  | codiag r w => exact Rgn.codiag r w
  | dinat r σ t => exact Rgn.dinat r σ t

theorem region_sound (h : RegionEq r s) : Rgn.Eqv r s := by
  induction h with
  | step h => exact region_rule_sound h
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | let_congr h _ ih => exact let_congr h.sound ih
  | letpair_congr h _ ih => exact letpair_congr h.sound ih
  | case_congr h _ _ il ir => exact case_congr h.sound il ir
  | wh_congr _ _ ih iw => exact Rgn.Eqv.wh_congr ih iw
  | uni e s t r _ _ _ _ ih => exact Rgn.uni e s t r ih

theorem paper_br_congr (x : Var L A) {a b : Tm S .pure Γ A}
    (h : ExprEq .paper a.up b.up) : RegionEq (br x a) (br x b) := by
  let k : Rgn S (A :: Γ) L := br x (.var .z)
  have bind (v : Tm S .pure Γ A) : RegionEq (let_ v k) (br x v) := by
    have e := RegionEq.step (.let_beta v k) ⟨Fragment.fits_up _ v, trivial⟩ trivial
    simpa only [k, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure] using e
  exact (bind a).symm.trans ((RegionEq.let_congr (a := a) (b := b) h (.refl k trivial)).trans (bind b))

theorem paper_lren (h : IsPaper r) (ρ : Ren L K) : IsPaper (r.lren ρ) := by
  induction r generalizing K <;> simp_all [IsPaper, Rgn.lren]

private theorem paper_one {r : Rgn S (A :: Γ) (A :: L)} (h : IsPaper r) :
    ∀ ⦃B : S.Ty⦄ (x : Var [A] B), IsPaper (Blocks.one r x)
  | _, .z => h
  | _, .s x => nomatch x

theorem region_endpoints (h : RegionEq r s) : IsPaper r ∧ IsPaper s := by
  induction h with
  | step _ hr hs => exact ⟨hr, hs⟩
  | refl _ hr => exact ⟨hr, hr⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih ik => exact ⟨ih.1, ik.2⟩
  | let_congr h _ ih | letpair_congr h _ ih =>
    exact ⟨⟨h.endpoints.1, ih.1⟩, h.endpoints.2, ih.2⟩
  | case_congr h _ _ il ir =>
    exact ⟨⟨h.endpoints.1, il.1, ir.1⟩, h.endpoints.2, il.2, ir.2⟩
  | wh_congr _ _ ih iw =>
    exact ⟨⟨ih.1, fun _ x => (iw x).1⟩, ih.2, fun _ x => (iw x).2⟩
  | uni _ _ _ _ hr hs ht =>
    exact ⟨⟨⟨paper_lren hr _, paper_one trivial⟩, paper_one hs⟩, hr, paper_one ht⟩

theorem widen_subst (a : Tm S ε Γ A) (σ : Subst Γ Δ) :
    widen (a.subst σ) = (widen a).subst σ := by
  cases ε with
  | pure => exact Tm.up_subst _ _
  | imp => rfl

theorem paper_ren (h : IsPaper r) (ρ : Ren Γ Δ) : IsPaper (r.ren ρ) := by
  induction r generalizing Δ <;> simp_all [IsPaper, Rgn.ren, widen_ren, Fragment.fits_ren]

theorem paper_subst (h : IsPaper r) (σ : Subst Γ Δ) : IsPaper (r.subst σ) := by
  induction r generalizing Δ <;> simp_all [IsPaper, Rgn.subst, widen_subst, Fragment.fits_subst]

private theorem paper_wk {σ : LSubst S Γ L K}
    (h : ∀ ⦃B : S.Ty⦄ (x : Var L B), IsPaper (σ x)) :
    ∀ ⦃B : S.Ty⦄ (x : Var L B), IsPaper (σ.wk (B := A) x) :=
  fun _ x => paper_ren (h x) _

private theorem paper_up {σ : LSubst S Γ L K}
    (h : ∀ ⦃B : S.Ty⦄ (x : Var L B), IsPaper (σ x)) (N : Ctx S) :
    ∀ ⦃B : S.Ty⦄ (x : Var (N ++ L) B), IsPaper (σ.up N x) := by
  intro B x
  refine Var.appCases N (motive := fun x => IsPaper (σ.up N x)) ?_ ?_ x
  · intro y
    simp only [LSubst.up, Var.appCases_appL, IsPaper]
  · intro y
    simpa only [LSubst.up, Var.appCases_appR] using paper_lren (h y) (Ren.appR N)

theorem paper_lsubst (h : IsPaper r) (σ : LSubst S Γ L K)
    (hs : ∀ ⦃B : S.Ty⦄ (x : Var L B), IsPaper (σ x)) : IsPaper (r.lsubst σ) := by
  induction r generalizing K with
  | br x a => exact paper_subst (hs x) _
  | let_ _ _ ih => exact ⟨h.1, ih h.2 _ (paper_wk hs)⟩
  | letpair _ _ ih => exact ⟨h.1, ih h.2 _ (paper_wk (paper_wk hs))⟩
  | case _ _ _ il ir => exact ⟨h.1, il h.2.1 _ (paper_wk hs), ir h.2.2 _ (paper_wk hs)⟩
  | wh N _ _ ih iw =>
    exact ⟨ih h.1 _ (paper_up hs N), fun _ x => iw x (h.2 x) _ (paper_wk (paper_up hs N))⟩

end SSA.LexEquations.Proofs
