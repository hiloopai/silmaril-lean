module

public import Silmaril.SSA.SSAParameters.Defs
import Silmaril.SSA.Krishnaswami.Ord.DeadLet.Thms
import Silmaril.SSA.Krishnaswami.Ord.Strict.Thms

/-! Dinaturality moves the argument adapters to every incoming edge. -/

public section

namespace SSA.Parameters.Proofs

variable {S : Sig} {Γ K L N M : Ctx S} {A B : S.Ty}

private theorem row_beta (r : Row S Γ K A B) :
    Rgn.Eqv ((r.body.ren Ren.wk.lift).subst₁ r.arg) r.before := by
  refine (Rgn.let_beta _ _).symm.trans ?_
  cases r with
  | keep b => exact Rgn.let_var_wk b
  | via _ _ => exact .refl _
  | drop b =>
    change Rgn.Eqv (.let_ (.unit (ε := .pure)) ((b.ren Ren.wk).ren Ren.wk.lift)) (b.ren Ren.wk)
    have eq : ((b.ren (Ren.wk (A := .unit))).ren (Ren.wk (A := A)).lift) =
        (b.ren (Ren.wk (A := A))).ren Ren.wk := by rw [Rgn.ren_ren, Rgn.ren_ren]; rfl
    rw [eq]
    exact Rgn.let_dead _ _

private theorem lookup_body (p : Plan S Γ K N M) (x : Var N A) :
    p.body (p.lookup x).2.1 = (p.lookup x).2.2.body := by
  induction p with
  | nil => nomatch x
  | cons row p ih => cases x with
    | z => rfl
    | s y => exact ih y

theorem apply_eqv (p : Plan S Γ (N ++ L) N M) (r : Rgn S Γ (N ++ L)) :
    Rgn.Eqv (p.apply r) (.wh N r p.before) := by
  refine (Rgn.dinat r p.forward (fun _ y => p.body y)).trans (Rgn.Eqv.wh_congr (.refl _) ?_)
  intro A x
  simp only [Plan.before, Plan.forward, Rgn.lsubst, Rgn.LSubst.wk, Rgn.LSubst.ext,
    Var.appCases_appL, lookup_body]
  exact row_beta _

end SSA.Parameters.Proofs
