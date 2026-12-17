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

variable {i : sig.CTy} {u v : RTm (model N) Γ l i}

theorem reflexive (u : RTm (model N) Γ l i) : Pass u u := by
  induction u with
  | stoup => exact .stoup
  | top => exact .top
  | fst _ h => exact .fst h
  | snd _ h => exact .snd h
  | pair _ _ h g => exact .pair h g
  | fix _ _ h g => exact .fix h g
  | slet _ _ h g => exact .slet h g
  | lam _ h => exact .lam h
  | _ => exact .keep _

theorem passSubst (h : Pass u v) (σ : Subst Γ Δ) : Pass (u.subst σ) (v.subst σ) := by
  induction h generalizing Δ with
  | keep => exact .keep _
  | head z => exact .head (headSubst z σ)
  | stoup => exact .stoup
  | top => exact .top
  | fst _ h => exact .fst (h σ)
  | snd _ h => exact .snd (h σ)
  | pair _ _ h g => exact .pair (h σ) (g σ)
  | fix _ _ h g => exact .fix (h σ) (g σ)
  | slet _ _ h g => exact .slet (h σ) (g σ)
  | lam _ h => exact .lam (h σ.lift)
  | app _ _ h => exact .app _ (h σ)
  | let_ _ _ h => exact .let_ _ (h σ.lift)
  | letpair _ _ h => exact .letpair _ (h σ.lift.lift)
  | case _ _ _ h g => exact .case _ (h σ.lift) (g σ.lift)
  | op _ _ h => exact .op _ (h σ.lift)
  | new _ h => exact .new (h σ.lift)
  | inhale _ _ h => exact .inhale _ (h σ.lift)
  | exhale _ _ h => exact .exhale _ (h σ.lift)
  | observe _ _ h => exact .observe _ (h σ.lift)

theorem passWk (h : Pass u v) (A : sig.Ty) : Pass (u.wk (A := A)) v.wk := by
  rw [wk_eq_subst, wk_eq_subst]
  exact passSubst h _

theorem lowersSubst (h : Lowers u v) (σ : Subst Γ Δ) : Lowers (u.subst σ) (v.subst σ) := by
  induction h with
  | refl => exact .refl
  | tail _ e a => exact a.tail (passSubst e σ)

end SSA.HeapGhostLowering.Proofs
