module

public import Silmaril.SSA.HeapGhostLowering.Defs
import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! Transport the chosen reductions. A substitution need not reflect
any of the patterns or preserve the set of names in scope. -/

public section
namespace SSA.HeapGhostLowering.Proofs
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {U V : Assn (model N) Γ} {r t : RTm (model N) Γ l .reg}

private theorem refillSubst (h : Refill U V r t) (σ : Subst Γ Δ) :
    Refill (U.substS σ) (V.substS σ) (r.subst σ) (t.subst σ) := by
  cases h with
  | exact U r u b =>
    exact .exact _ _ (fun δ => u _) (fun δ w => b ((model N).substEnv σ δ) w)
  | write => simp only [ptAny_substS, pt_substS, RTm.subst, tm_subst_pair, subst_wk]; exact .write ..
  | overwrite => simp only [ptAny_substS, RTm.subst, tm_subst_pair, subst_wk]; exact .overwrite ..
  | free => simp only [ptAny_substS, RTm.subst, subst_wk]; exact .free ..

theorem headSubst (h : Head r t) (σ : Subst Γ Δ) : Head (r.subst σ) (t.subst σ) := by
  cases h with
  | pick => exact .pick _
  | allocate v k =>
    simp only [expand, RTm.subst, Assn.substS_wk, pt_substS, Tm.subst_wk, subst_wk]
    simp only [Tm.subst, Subst.lift, Tm.up_pure]
    exact .allocate (v.subst σ) (k.subst σ.lift)
  | exchange z =>
    simp only [RTm.subst, Assn.substS_wk, subst_wk]
    exact .exchange (refillSubst z σ)

theorem headWk (h : Head r t) (A : sig.Ty) : Head (r.wk (A := A)) t.wk := by
  rw [wk_eq_subst, wk_eq_subst]
  exact headSubst h _

end SSA.HeapGhostLowering.Proofs
