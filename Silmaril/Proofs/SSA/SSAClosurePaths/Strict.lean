module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Collect

/-! Each split ANF case performs one jump to its selected arm. -/

public section

namespace SSA.Closure.Paths.Proofs

open SSA.Ord Process

variable {M : Schema} (I : Runtime M) {Γ L N : Ctx M.sig} {Z : Type} {A B : M.sig.Ty}

theorem term_val (v : Val M.sig Γ A) (γ : I.ctx Γ) (k : I.val A → Process I Z) :
    term I v.tm γ k = k (I.model.interpP v.tm γ) := by
  induction v with
  | unit => rw [Val.tm, term, Interp.interpP]; rfl
  | var _ => rw [Val.tm, term, Interp.interpP]
  | inl _ i | inr _ i => rw [Val.tm, term, i, Interp.interpP]; rfl
  | pair _ _ i j => rw [Val.tm, term, i, j, Interp.interpP]; rfl

theorem region_cases (v : Val M.sig Γ (.sum A B))
    (a : SRgn M.sig (A :: Γ) L) (b : SRgn M.sig (B :: Γ) L)
    (γ : I.ctx Γ) (k : Target I L → Process I Z) :
    region I false (SRgn.tmr [A, B] (.case v (.br .z (.var .z)) (.br (.s .z) (.var .z)))
      (SRgn.caseBlocks (a.lren (Ren.appR [A,B])) (b.lren (Ren.appR [A,B])))).rgn γ k =
      tick (Sum.elim (fun x => region I false a.rgn (γ,x) k)
        (fun y => region I false b.rgn (γ,y) k) (I.model.interpP v.tm γ)) := by
  rw [SRgn.rgn, region_wh, Tmr.rgn, region, term_val]
  cases I.model.interpP v.tm γ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Tmr.rgn, region,
      Val.tm, term, cat, Var.appCases]
  all_goals erw [group_eq, SRgn.caseBlocks, SRgn.rgn_lren, region_lren, cat_right, Interp.var_z]; rfl

theorem strict (r : ARgn M.sig Γ L) (γ : I.ctx Γ) (k : Target I L → Process I Z) :
    region I false r.ssa.rgn γ k = region I true r.rgn γ k := by
  induction r with
  | br => rfl
  | let_ _ _ i | pop _ _ _ i | eop _ _ _ i | letpair _ _ i =>
    simp only [ARgn.ssa, SRgn.rgn, ARgn.rgn, region, i]
  | abort v _ _ => exact (I.model.interpP v.tm γ).elim
  | case _ _ _ i j =>
    simp only [ARgn.ssa, region_cases, i, j, ARgn.rgn, region, term_val, ↓reduceIte]
  | wh N r W i j =>
    rw [ARgn.ssa, collect I γ k r.ssa rfl, i, ARgn.rgn, region_wh]
    simp only [group, j]

end SSA.Closure.Paths.Proofs
