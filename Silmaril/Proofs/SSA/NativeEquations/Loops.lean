module

public import Silmaril.SSA.NativeEquations.Loops.Defs
import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms

/-! # Discharging the loop-block hypothesis by projection from a restricted record -/

public section

namespace SSA.NativeEquations.Proofs

variable {S : Sig} {Γ L : Ctx S} {A B : S.Ty}

theorem loopCFG_eqv (x : Var L B) (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    Rgn.Eqv (loopCFG x a b) (send x (.iter a b)) := by
  let q : Reg S (B :: Γ) (lty L) := .app (LTm.proj x .stoup) (.var .z)
  change LEqv (a.Cren (Ren.id Γ) _) ((Tm.iter a b).Cren (Ren.id Γ) q)
  rw [Tm.Cren_iter, LTm.wk, Tm.Loop_ren]
  apply Tm.Cren_congr
  apply Ord.wh_loop
  rw [Tm.Cren_eq_C]
  simp only [Rgn.Blocks.one, Rgn.tr]
  apply Tm.Cren_congr
  simp only [q, LTm.ren, Tm.ren, Ren.lift, LTm.proj_ren, LTm.ssubst, LTm.proj_ssubst]
  refine LEqv.case_congr (.refl _) (.app_congr ?_ (.refl _)) (.refl _)
  exact (LEqv.proj_rstr (Ren.appR [A]) .stoup x).symm

end SSA.NativeEquations.Proofs
