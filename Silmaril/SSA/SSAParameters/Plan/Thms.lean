module

public import Silmaril.SSA.SSAParameters.Defs
import Silmaril.Proofs.SSA.SSAParameters.Parameters

/-! New block parameter equations for Neel Krishnaswami's lexical SSA. -/

public section

namespace SSA.Parameters.Plan

variable {S : Sig} {Γ L N M : Ctx S} {A : S.Ty}
variable (p : Plan S Γ (N ++ L) N M) (r : Rgn S Γ (N ++ L))

/-- Simultaneous parameter changes preserve inherited equality, even in cycles. -/
theorem apply_eqv : Rgn.Eqv (p.apply r) (.wh N r p.before) :=
  Proofs.apply_eqv p r

/-- Bodies can also be put into the required form by local equations. -/
theorem apply_eqv_of (W : Blocks S Γ L N)
    (h : ∀ ⦃A⦄ (x : Var N A), Rgn.Eqv (p.before x) (W x)) :
    Rgn.Eqv (p.apply r) (.wh N r W) :=
  (p.apply_eqv r).trans (Rgn.Eqv.wh_congr (.refl r) h)

theorem jump (x : Var N A) (a : Tm S .pure Γ A) :
    (Rgn.br x.appL a).lsubst p.jumps =
      .br (p.lookup x).2.1.appL ((p.lookup x).2.2.arg.subst₁ a) := by
  simp only [jumps, Rgn.lsubst, Rgn.LSubst.ext, Var.appCases_appL, forward, Rgn.subst₁, Rgn.subst]

theorem exit (x : Var L A) (a : Tm S .pure Γ A) :
    (Rgn.br (Var.appR N x) a).lsubst p.jumps = .br (Var.appR M x) a := by
  simp only [jumps, Rgn.lsubst, Rgn.LSubst.ext, Var.appCases_appR, Rgn.subst₁, Rgn.subst,
    Tm.subst, Subst.cons, Tm.up_pure]

end SSA.Parameters.Plan
