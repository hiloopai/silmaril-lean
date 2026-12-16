module

public import Silmaril.SSA.NativeEquations.Regions.Defs
import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms

/-! # A pure back edge is a self-loop in both source presentations -/

public section

namespace SSA.NativeEquations.Proofs

variable {S : Sig} {Γ L : Ctx S} {A B : S.Ty}

theorem selfLoop_eqv (a : Tm S .imp Γ A) (x : Var L B) :
    Rgn.Eqv (selfLoop a) (send x (.iter a (.inr (.var .z)))) := by
  let b : Tm S .imp (A :: Γ) (.sum B A) := .inr (.var .z)
  let q : Reg S (B :: Γ) (lty L) := .app (LTm.proj x .stoup) (.var .z)
  change LEqv (a.Cren (Ren.id Γ) _) ((Tm.iter a b).Cren (Ren.id Γ) q)
  rw [Tm.Cren_iter, LTm.wk, Tm.Loop_ren]
  apply Tm.Cren_congr
  apply Ord.wh_loop
  apply LEqv.symm
  simp only [b, Tm.Cren, Ren.lift]
  apply LEqv.trans (LEqv.let_beta _ _)
  rw [LTm.wk₁_subst_cons_id_lift]
  simp only [Tm.subst, Subst.cons, Tm.up_pure, LTm.subst₁, LTm.subst]
  refine (LEqv.case_beta_r _ _ _).trans (.of_eq ?_)
  simp only [Rgn.Blocks.one, Rgn.tr, LTm.proj, LTm.subst₁, LTm.subst,
    Tm.subst, Subst.lift, Subst.cons, Tm.up_pure]

end SSA.NativeEquations.Proofs
