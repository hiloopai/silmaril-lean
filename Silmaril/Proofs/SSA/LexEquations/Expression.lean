module

public import Silmaril.SSA.LexEquations.Expression.Defs

/-! New proofs of the expression part of (E3) in Neel Krishnaswami's
`notes/ssa.md` §2.7 and of the converse with iteration. -/

public section

namespace SSA.LexEquations.Proofs

open Tm

variable {S : Sig} {Γ Δ : Ctx S} {A B : S.Ty} {F : Fragment}
  {a b : Tm S .imp Γ A}

theorem fits_iter {ε : Eff} (a : Tm S ε Γ A) : Fragment.iter.fits a := by
  induction a <;> simp_all [Fragment.fits]

theorem fits_up {ε : Eff} (F : Fragment) (v : Tm S .pure Γ A) : F.fits (v.up (ε := ε)) := by
  fun_induction Tm.up (ε := ε) v <;> simp_all [Fragment.fits]

theorem fits_ren {ε : Eff} (F : Fragment) (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    F.fits (a.ren ρ) ↔ F.fits a := by
  induction a generalizing Δ <;>
    simp_all [Tm.ren, Fragment.fits]

theorem fits_subst {ε : Eff} (F : Fragment) (a : Tm S ε Γ A) (σ : Subst Γ Δ) :
    F.fits (a.subst σ) ↔ F.fits a := by
  induction a generalizing Δ <;>
    simp_all [Tm.subst, Fragment.fits, fits_up]

theorem initial_expr (v : Tm S .pure Γ .zero) (a b : Tm S .imp Γ A) : Eqv a b := by
  have h (c : Tm S .imp Γ A) : Eqv (abort v.up) c := by
    simpa only [subst₁_wk] using Eqv.zero_eta_pure v c.wk
  exact (h a).symm.trans (h b)

theorem rule_sound (h : ExprRule a b) : Eqv a b := by
  cases h with
  | initial x => exact initial_expr (.var x) _ _
  | terminal u v => exact (Eqv.unit_eta u).trans (Eqv.unit_eta v).symm
  | let_pop_bind => exact Eqv.let_pop_bind _ _ _
  | let_eop_bind => exact Eqv.let_eop_bind _ _ _
  | let_abort_bind => exact Eqv.let_abort_bind _ _
  | let_beta => exact .let_beta _ _
  | let_eta => exact .let_eta _
  | let_assoc => exact .let_assoc _ _ _
  | let_pair_assoc => exact .let_pair_assoc _ _ _
  | let_case => exact .let_case _ _ _ _
  | pair_beta => exact .pair_beta _ _ _
  | pair_eta => exact .pair_eta _
  | letpair_bind => exact .letpair_bind _ _
  | case_beta_l => exact .case_beta_l _ _ _
  | case_beta_r => exact .case_beta_r _ _ _
  | case_eta => exact .case_eta _
  | case_bind => exact .case_bind _ _ _

theorem endpoints (h : ExprEq F a b) : F.fits a ∧ F.fits b := by
  induction h <;> simp_all [Fragment.fits, fits_iter]

theorem expr_sound (h : ExprEq F a b) : Eqv a b := by
  induction h with
  | step h => exact rule_sound h
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | let_congr _ _ ih ik => exact .let_congr ih ik
  | pair_congr _ _ ih ik => exact .pair_congr ih ik
  | letpair_congr _ _ ih ik => exact .letpair_congr ih ik
  | inl_congr _ ih => exact .inl_congr ih
  | inr_congr _ ih => exact .inr_congr ih
  | case_congr _ _ _ ih il ir => exact .case_congr ih il ir
  | abort_congr _ ih => exact .abort_congr ih
  | iter_congr _ _ _ ih ik => exact .iter_congr ih ik
  | iter_bind => exact .iter_bind _ _
  | iter_beta => exact .iter_beta _ _
  | let_iter => exact .let_iter _ _ _
  | codiag => exact .codiag _ _
  | unif _ _ _ _ _ _ ih => exact .unif _ _ _ _ ih

theorem pop_bind (p : S.POp) (a : Tm S .imp Γ (S.psrc p)) (ha : F.fits a) :
    ExprEq F (pop p a) (let_ a (pop p (var .z))) := by
  have h := ExprEq.step (F := F) (.let_pop_bind p a (var .z))
    ⟨ha, trivial⟩ ⟨ha, trivial, trivial⟩
  exact (ExprEq.step (F := F) (.let_eta (pop p a)) ⟨ha, trivial⟩ ha).symm.trans
    (h.trans (.let_congr (.refl _ ha) (.step (.let_eta _) ⟨trivial, trivial⟩ trivial)))

theorem eop_bind (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) (hf : F ≠ .value) (ha : F.fits a) :
    ExprEq F (eop f a) (let_ a (eop f (var .z))) := by
  have h := ExprEq.step (F := F) (.let_eop_bind f a (var .z))
    ⟨⟨hf, ha⟩, trivial⟩ ⟨ha, ⟨hf, trivial⟩, trivial⟩
  exact (ExprEq.step (F := F) (.let_eta (eop f a)) ⟨⟨hf, ha⟩, trivial⟩ ⟨hf, ha⟩).symm.trans
    (h.trans (.let_congr (.refl _ ha)
      (.step (.let_eta _) ⟨⟨hf, trivial⟩, trivial⟩ ⟨hf, trivial⟩)))

theorem abort_bind (a : Tm S .imp Γ .zero) (ha : F.fits a) :
    ExprEq F (abort (A := A) a) (let_ a (abort (var .z))) := by
  have h := ExprEq.step (F := F) (.let_abort_bind (A := A) a (var .z))
    ⟨ha, trivial⟩ ⟨ha, trivial, trivial⟩
  exact (ExprEq.step (F := F) (.let_eta (abort (A := A) a)) ⟨ha, trivial⟩ ha).symm.trans
    (h.trans (.let_congr (.refl _ ha) (.step (.let_eta _) ⟨trivial, trivial⟩ trivial)))

theorem pop_congr (p : S.POp) {a b : Tm S .imp Γ (S.psrc p)} (h : ExprEq F a b) :
    ExprEq F (pop p a) (pop p b) := by
  obtain ⟨ha, hb⟩ := endpoints h
  exact (pop_bind p a ha).trans
    ((ExprEq.let_congr h (.refl (pop p (var .z)) trivial)).trans (pop_bind p b hb).symm)

theorem eop_congr (f : S.EOp) {a b : Tm S .imp Γ (S.esrc f)} (hf : F ≠ .value)
    (h : ExprEq F a b) : ExprEq F (eop f a) (eop f b) := by
  obtain ⟨ha, hb⟩ := endpoints h
  exact (eop_bind f a hf ha).trans
    ((ExprEq.let_congr h (.refl (eop f (var .z)) ⟨hf, trivial⟩)).trans (eop_bind f b hf hb).symm)

theorem pair_bind (a : Tm S .imp Γ A) (b : Tm S .imp Γ B) (ha : F.fits a) (hb : F.fits b) :
    ExprEq F (pair a b) (let_ a (let_ b.wk (pair (var (.s .z)) (var .z)))) := by
  have h := ExprEq.step (F := F) (.pair_eta (pair a b))
    ⟨⟨ha, hb⟩, trivial, trivial⟩ ⟨ha, hb⟩
  exact h.symm.trans (.step (.pair_beta _ _ _) (endpoints h).1
    ⟨ha, (fits_ren F _ _).2 hb, trivial, trivial⟩)

theorem inl_bind (a : Tm S .imp Γ A) (ha : F.fits a) :
    ExprEq F (inl (B := B) a) (let_ a (inl (var .z))) := by
  have h := ExprEq.step (F := F) (.case_eta (inl (B := B) a)) ⟨ha, trivial, trivial⟩ ha
  exact h.symm.trans (.step (.case_beta_l _ _ _) (endpoints h).1 ⟨ha, trivial⟩)

theorem inr_bind (b : Tm S .imp Γ B) (hb : F.fits b) :
    ExprEq F (inr (A := A) b) (let_ b (inr (var .z))) := by
  have h := ExprEq.step (F := F) (.case_eta (inr (A := A) b)) ⟨hb, trivial, trivial⟩ hb
  exact h.symm.trans (.step (.case_beta_r _ _ _) (endpoints h).1 ⟨hb, trivial⟩)

theorem init (a : Tm S .imp Γ .zero) (b c : Tm S .imp (A :: Γ) B)
    (ha : F.fits a) (hb : F.fits b) (hc : F.fits c) :
    ExprEq F (let_ (abort a) b) (let_ (abort a) c) := by
  have pull (d : Tm S .imp (A :: Γ) B) (hd : F.fits d) :=
    ExprEq.step (F := F) (.let_abort_bind a d) ⟨ha, hd⟩ ⟨ha, trivial, (fits_ren F _ _).2 hd⟩
  exact (pull b hb).trans ((ExprEq.let_congr (.refl _ ha)
    (.step (.initial .z _ _) (endpoints (pull b hb)).2.2 (endpoints (pull c hc)).2.2)).trans
    (pull c hc).symm)

private theorem iter_step (h : ExprRule a b) : ExprEq .iter a b :=
  .step h (fits_iter _) (fits_iter _)

theorem expr_complete (h : Eqv a b) : ExprEq .iter a b := by
  induction h with
  | refl => exact .refl _ (fits_iter _)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | pop_congr p _ ih => exact pop_congr p ih
  | eop_congr f _ ih => exact eop_congr f (by simp) ih
  | let_congr _ _ ih ik => exact .let_congr ih ik
  | pair_congr _ _ ih ik => exact .pair_congr ih ik
  | letpair_congr _ _ ih ik => exact .letpair_congr ih ik
  | inl_congr _ ih => exact .inl_congr ih
  | inr_congr _ ih => exact .inr_congr ih
  | case_congr _ _ _ ih il ir => exact .case_congr ih il ir
  | abort_congr _ ih => exact .abort_congr ih
  | iter_congr _ _ ih ik => exact .iter_congr rfl ih ik
  | let_eta => exact iter_step (.let_eta _)
  | let_beta => exact iter_step (.let_beta _ _)
  | let_assoc => exact iter_step (.let_assoc _ _ _)
  | pop_bind => exact pop_bind _ _ (fits_iter _)
  | eop_bind => exact eop_bind _ _ (by simp) (fits_iter _)
  | pair_bind => exact pair_bind _ _ (fits_iter _) (fits_iter _)
  | inl_bind => exact inl_bind _ (fits_iter _)
  | inr_bind => exact inr_bind _ (fits_iter _)
  | letpair_bind => exact iter_step (.letpair_bind _ _)
  | case_bind => exact iter_step (.case_bind _ _ _)
  | abort_bind => exact abort_bind _ (fits_iter _)
  | unit_eta v => simpa only [Tm.up] using iter_step (.terminal v .unit)
  | pair_beta => exact iter_step (.pair_beta _ _ _)
  | pair_eta => exact iter_step (.pair_eta _)
  | let_pair_assoc => exact iter_step (.let_pair_assoc _ _ _)
  | case_beta_l => exact iter_step (.case_beta_l _ _ _)
  | case_beta_r => exact iter_step (.case_beta_r _ _ _)
  | case_eta => exact iter_step (.case_eta _)
  | let_case => exact iter_step (.let_case _ _ _ _)
  | init => exact init _ _ _ (fits_iter _) (fits_iter _) (fits_iter _)
  | iter_bind => exact .iter_bind rfl _ _
  | iter_beta => exact .iter_beta rfl _ _
  | let_iter => exact .let_iter rfl _ _ _
  | codiag => exact .codiag rfl _ _
  | unif _ _ _ _ _ ih => exact .unif rfl _ _ _ _ ih

theorem initial_of_pure (v : Tm S .pure Γ .zero) (ha : F.fits a) (hb : F.fits b) :
    ExprEq F a b := by
  have bind (c : Tm S .imp Γ A) (hc : F.fits c) : ExprEq F (let_ v.up c.wk) c := by
    have h := ExprEq.step (F := F) (.let_beta v c.wk)
      ⟨fits_up F _, (fits_ren F _ _).2 hc⟩ (by rwa [subst₁_wk])
    simpa only [subst₁_wk] using h
  exact (bind a ha).symm.trans ((ExprEq.let_congr (.refl _ (fits_up F v))
    (.step (.initial .z _ _) ((fits_ren F _ _).2 ha) ((fits_ren F _ _).2 hb))).trans (bind b hb))

private theorem step_subst (h : ExprRule a b) (ha : F.fits a) (hb : F.fits b)
    (σ : Subst Γ Δ) : ExprEq F (a.subst σ) (b.subst σ) := by
  have hl := (fits_subst F a σ).2 ha
  have hr := (fits_subst F b σ).2 hb
  cases h
  case initial x => exact initial_of_pure (σ x) hl hr
  all_goals
    refine .step ?_ hl hr
    simp only [Tm.subst, ← up_subst, Subst.lift, Tm.up, Tm.ren, subst_subst₁,
      subst_wk, subst_wk₁, subst_wk₁₂, subst_wk_lift_lift]
  case terminal => exact .terminal _ _
  case let_beta => exact .let_beta _ _
  case let_eta => exact .let_eta _
  case let_assoc => exact .let_assoc _ _ _
  case let_pair_assoc => exact .let_pair_assoc _ _ _
  case let_case => exact .let_case _ _ _ _
  case pair_beta => exact .pair_beta _ _ _
  case pair_eta => exact .pair_eta _
  case letpair_bind => exact .letpair_bind _ _
  case case_beta_l => exact .case_beta_l _ _ _
  case case_beta_r => exact .case_beta_r _ _ _
  case case_eta => exact .case_eta _
  case case_bind => exact .case_bind _ _ _
  case let_pop_bind => exact .let_pop_bind _ _ _
  case let_eop_bind => exact .let_eop_bind _ _ _
  case let_abort_bind => exact .let_abort_bind _ _

theorem subst (h : ExprEq F a b) (σ : Subst Γ Δ) : ExprEq F (a.subst σ) (b.subst σ) := by
  by_cases hf : F = .iter
  · subst F
    exact expr_complete ((expr_sound h).subst σ)
  induction h generalizing Δ with
  | step h ha hb => exact step_subst h ha hb σ
  | refl a ha => exact .refl _ ((fits_subst F _ _).2 ha)
  | symm _ ih => exact (ih σ).symm
  | trans _ _ ih ik => exact (ih σ).trans (ik σ)
  | let_congr _ _ ih ik => exact .let_congr (ih σ) (ik σ.lift)
  | pair_congr _ _ ih ik => exact .pair_congr (ih σ) (ik σ)
  | letpair_congr _ _ ih ik => exact .letpair_congr (ih σ) (ik σ.lift.lift)
  | inl_congr _ ih => exact .inl_congr (ih σ)
  | inr_congr _ ih => exact .inr_congr (ih σ)
  | case_congr _ _ _ ih il ir => exact .case_congr (ih σ) (il σ.lift) (ir σ.lift)
  | abort_congr _ ih => exact .abort_congr (ih σ)
  | iter_congr he | iter_bind he | iter_beta he | let_iter he | codiag he | unif he =>
    exact (hf he).elim

theorem value_fits {ε : Eff} (a : Tm S ε Γ A) (ha : Fragment.value.fits a) :
    Fragment.paper.fits a := by
  induction a <;> simp_all [Fragment.fits]

theorem value_paper (h : ExprEq .value a b) : ExprEq .paper a b := by
  induction h with
  | step h ha hb => exact .step h (value_fits _ ha) (value_fits _ hb)
  | refl _ ha => exact .refl _ (value_fits _ ha)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | let_congr _ _ ih ik => exact .let_congr ih ik
  | pair_congr _ _ ih ik => exact .pair_congr ih ik
  | letpair_congr _ _ ih ik => exact .letpair_congr ih ik
  | inl_congr _ ih => exact .inl_congr ih
  | inr_congr _ ih => exact .inr_congr ih
  | case_congr _ _ _ ih il ir => exact .case_congr ih il ir
  | abort_congr _ ih => exact .abort_congr ih
  | iter_congr he | iter_bind he | iter_beta he | let_iter he | codiag he | unif he =>
    cases he

end SSA.LexEquations.Proofs
