module

public import Silmaril.SSA.LexicalReflection.Iteration.Thms
import Silmaril.SSA.LexEquations.Finite.Thms

public section

namespace SSA.LexicalReflection.Proofs

open Rgn LexEquations Tm

variable {S : Sig} {Γ L : Ctx S} {A B C D : S.Ty} {a b : Tm S .imp Γ A}

private theorem eq_of {r s : Rgn S Γ L} (hr : IsPaper r) (h : r = s) : RegionEq r s :=
  h ▸ .refl r hr

private theorem pure_up (v : Tm S .pure Γ A) : RegionEq (quote (v.up (ε := .imp))) (ret v) := by
  rw [quote_up]; exact quote_pure _

private theorem quote_pair_eta (a : Tm S .imp Γ (.prod A B)) :
    RegionEq (quote (.letpair a (.pair (.var (.s .z)) (.var .z)))) (quote a) := by
  have e := RegionEq.expand_pair (r := ret (Γ := .prod A B :: Γ) (.var .z)) trivial
  simp only [ret, Rgn.subst, Tm.subst, Subst.pair, Subst.cons, Tm.up_pure] at e
  have v := pure_up (.pair (.var (.s .z)) (.var .z) : Tm S .pure (B :: A :: Γ) (.prod A B))
  simp only [Tm.up] at v
  rw [quote]
  refine RegionEq.trans ?_ (eq_of (quote_paper a) (bind_ret _).symm).symm
  apply bind_congr (.refl _ (quote_paper a))
  refine RegionEq.trans ?_ e.symm
  exact .letpair_congr (.refl _ (Fragment.fits_up _ _)) (v.ren _)

private theorem quote_case_eta (a : Tm S .imp Γ (.sum A B)) :
    RegionEq (quote (.case a (.inl (.var .z)) (.inr (.var .z)))) (quote a) := by
  have e := RegionEq.expand_sum (r := ret (Γ := .sum A B :: Γ) (.var .z)) trivial
  simp only [ret, Rgn.subst, Tm.subst, Subst.cons, Tm.up_pure] at e
  have l := pure_up (.inl (.var .z) : Tm S .pure (A :: Γ) (.sum A B))
  have r := pure_up (.inr (.var .z) : Tm S .pure (B :: Γ) (.sum A B))
  simp only [Tm.up] at l r
  rw [quote_case]
  refine RegionEq.trans ?_ (eq_of (quote_paper a) (bind_ret _).symm).symm
  apply bind_congr (.refl _ (quote_paper a))
  exact (branch_congr l r).trans e.symm

private theorem quote_pair_beta (a : Tm S .imp Γ A) (b : Tm S .imp Γ B)
    (c : Tm S .imp (B :: A :: Γ) C) :
    RegionEq (quote (.letpair (.pair a b) c)) (quote (.let_ a (.let_ b.wk c))) := by
  simp only [quote, Tm.wk, quote_ren, bind_assoc]
  apply bind_congr (.refl _ (quote_paper a))
  apply bind_congr (.refl _ ((quote_paper b).ren _))
  rw [ret_bind]
  simp only [Rgn.ren, Tm.ren, Ren.lift, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons,
    Tm.up, Rgn.ren_ren, ← Ren.lift_comp, Ren.wk_comp_lift, ren_subst, ← Subst.lift_renL]
  have σ : Subst.renL ((Ren.wk.comp Ren.wk).comp Ren.wk.lift)
      ((Subst.id (B :: A :: Γ)).cons (.pair (.var (.s .z)) (.var .z))) =
      Subst.ofRen ((Ren.wk (A := A)).comp (Ren.wk (A := B))) := rfl
  rw [σ, Subst.lift_ofRen, Subst.lift_ofRen, region_subst_ofRen]
  let r := (quote c).ren ((Ren.wk (A := A)).comp (Ren.wk (A := B))).lift.lift
  have hr : IsPaper r := (quote_paper c).ren _
  have h := RegionEq.step (RegionRule.letpair_pair (.var (ε := .pure) (.s .z)) (.var .z) r)
    ⟨Fragment.fits_up _ _, hr⟩ ⟨Fragment.fits_up _ _, Fragment.fits_up _ _, hr⟩
  refine h.trans ?_
  refine (RegionEq.let_congr (.refl _ (Fragment.fits_up _ _)) (RegionEq.beta _ hr)).trans ?_
  refine (RegionEq.beta _ (hr.subst _)).trans ?_
  apply eq_of ((hr.subst _).subst _)
  dsimp only [r, Rgn.subst₁]
  rw [ren_subst, region_subst_comp]
  conv_rhs => rw [← region_subst_id (quote c)]
  congr 1
  funext D x
  cases x with
  | z => simp only [Subst.comp, Subst.renL, Ren.lift, Ren.wk, Subst.cons, Subst.id, Tm.ren, Tm.subst, Tm.up]
  | s y => cases y <;> simp only [Subst.comp, Subst.renL, Ren.lift, Ren.wk, Ren.comp, Subst.cons, Subst.id, Tm.subst, Tm.up]

private theorem quote_rule (h : ExprRule a b) : RegionEq (quote a) (quote b) := by
  cases h with
  | initial x _ _ => exact .step (.initial x _ _) (quote_paper _) (quote_paper _)
  | terminal u v =>
    exact (pure_up u).trans ((RegionEq.br_congr .z (.step (.terminal u v)
      (Fragment.fits_up _ u) (Fragment.fits_up _ v))).trans (pure_up v).symm)
  | let_beta v b =>
    exact (bind_congr (pure_up v) (.refl _ (quote_paper b))).trans
      (quote_subst b ((Subst.id _).cons v)).symm
  | let_eta a => exact eq_of (quote_paper _) (bind_ret _)
  | let_assoc a b c =>
    apply eq_of (quote_paper _)
    simp only [quote, Tm.wk₁, quote_ren, bind_assoc]
  | let_pair_assoc a b c =>
    apply eq_of (quote_paper _)
    simp only [quote, Tm.wk₁₂, quote_ren, bind_assoc, bind_letpair, bind_ren, Rgn.ren_ren,
      ← Ren.lift_comp]
    rfl
  | let_case =>
    apply eq_of (quote_paper _)
    simp only [quote, Tm.wk₁, quote_ren, bind_assoc, bind_case, bind_ren, Rgn.ren_ren,
      ← Ren.lift_comp, Ren.wk_comp_lift]
  | let_pop_bind | let_eop_bind | let_abort_bind =>
    apply eq_of (quote_paper _)
    simp only [quote, Tm.wk₁, quote_ren, bind_assoc, ret_bind]
    simp only [bindR, lsubst, single, ret, Rgn.subst₁, Rgn.subst, Tm.subst, Subst.cons, Subst.lift, Tm.up]
  | pair_beta => exact quote_pair_beta _ _ _
  | pair_eta => exact quote_pair_eta _
  | case_eta => exact quote_case_eta _
  | letpair_bind | case_bind =>
    apply eq_of (quote_paper _)
    simp only [quote, Tm.wk₁, quote_ren, ret_bind, Rgn.subst₁, Rgn.subst,
      Tm.subst, Subst.cons, Tm.up, ren_subst, ← Subst.lift_renL, Subst.renL_wk_cons,
      Subst.lift_id, region_subst_id]
  | case_beta_l a b c =>
    rw [quote_case]
    simp only [quote, bind_assoc]
    exact bind_congr (.refl _ (quote_paper a)) (inject_left _ _ (quote_paper b) (quote_paper c))
  | case_beta_r a b c =>
    rw [quote_case]
    simp only [quote, bind_assoc]
    exact bind_congr (.refl _ (quote_paper a)) (inject_right _ _ (quote_paper b) (quote_paper c))

/-- The iteration rules are available in the source derivation only.
Every target inference uses the independent region presentation. -/
theorem quote_exprEq {F : Fragment} (h : ExprEq F a b) : RegionEq (quote a) (quote b) := by
  induction h with
  | step h _ _ => exact quote_rule h
  | refl a _ => exact .refl _ (quote_paper a)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | let_congr _ _ ih ik => exact bind_congr ih ik
  | pair_congr _ _ ih ik => exact bind_congr ih (bind_congr (ik.ren _) (.refl _ trivial))
  | letpair_congr _ _ ih ik =>
    exact bind_congr ih (.letpair_congr (.refl _ (Fragment.fits_up _ _)) (ik.ren _))
  | inl_congr _ ih | inr_congr _ ih | abort_congr _ ih => exact bind_congr ih (.refl _ trivial)
  | case_congr _ _ _ ih il ir => exact bind_congr ih (branch_congr il ir)
  | iter_congr _ _ _ ih ik => exact loop_congr ih (bind_congr ik (.refl _ (route_paper _ _)))
  | iter_bind => exact quote_iter_bind _ _
  | iter_beta => exact quote_iter_beta _ _
  | let_iter => exact quote_let_iter _ _ _
  | codiag => exact quote_codiag _ _
  | unif _ _ _ _ _ _ ih => exact quote_uniform _ _ _ _ ih

/-- Every λ_iter equation yields a paper-region equation. -/
theorem quote_eqv (h : SSA.Eqv a b) : RegionEq (quote a) (quote b) := by
  exact quote_exprEq (ExprEq.iter_iff.mpr h)

end SSA.LexicalReflection.Proofs
