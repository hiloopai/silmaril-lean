module

public import Silmaril.Proofs.SSA.LabelHandoffs.Typing

@[expose] public noncomputable section
namespace SSA.LabelHandoffs.Proofs
open Ref Nom SSA.Std BaseStructure BasePreservation.Escape SepAlg
open scoped ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
    {A : sig.Ty} {σ : Subst Γ Δ} {b : Bool}

variable {c : Rule} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

theorem eqStep (test : internal c = true → b = true)
    (a : Step (specs N) (HeapTypicality.effects N) (Works b) c (.eqLab L t u M)) :
    Works b (.eqLab L t u M) := by
  cases a with
  | congLam a => exact a.elim
  | reflLab a => exact fun σ D h => .reflLab (a σ D h)
  | symmLab a => exact fun σ D h => .symmLab (a σ D h)
  | transLab a e => exact fun σ D h => .transLab (a σ D h) (e σ D h)
  | subEq a e => exact fun σ D h => .subEq (a σ D h) (sub D (e.substS σ))
  | narrowEqLab a e => exact fun σ D h => .narrowEqLab (a σ D h) (out_sub D (e.substS σ))
  | effEqLab a e f =>
    intro Δ σ D h
    cases b
    · exact .effEqLab (a σ D h) (subst_set_eq e σ) (in_eq σ D f)
    · exact .effEqLab (a σ D h) (in_eq σ D e) (in_eq σ D f)
  | frameEqLab a F =>
    intro Δ σ D h
    rw [LTyR.substS_star, LTyR.substS_star, star, out_star]
    exact .frameEqLab (a σ D h) _
  | congFst a => exact fun σ D h => .congFst (a σ D h)
  | congSnd a => exact fun σ D h => .congSnd (a σ D h)
  | congPair a e => exact fun σ D h => .congPair (a σ D h) (e σ D h)
  | congSletLab a e =>
    cases test rfl
    exact fun σ D h => .congSletLab (a σ D h) (e σ D h)
  | congFix a e =>
    cases test rfl
    exact fun σ D h => .congFix (a σ D h) (e σ D h)
  | andBeta1 a e => exact fun σ D h => .andBeta1 (a σ D h) (e σ D h)
  | andBeta2 a e => exact fun σ D h => .andBeta2 (a σ D h) (e σ D h)
  | andEta a e => exact fun σ D h => .andEta (a σ D h) (e σ D h)
  | topEta a e => exact fun σ D h => .topEta (a σ D h) (e σ D h)
  | arrEta a e =>
    intro Δ σ D h
    have p := a σ D h
    simp only [RTm.subst, subst_wk, Tm.subst_lift_z] at p ⊢
    exact .arrEta p (e σ D h)
  | stoupBetaLab a e =>
    intro Δ σ D h
    have p := e σ D h
    rw [ssubst_subst] at p ⊢
    exact .stoupBetaLab (a σ D h) p
  | fixBeta a e | fixNat a e | fixDiag a e =>
    intro Δ σ D h
    have p := a σ D h
    have q := e σ D h
    simp only [RTm.subst, ssubst_subst] at p q ⊢
    first | exact .fixBeta p q | exact .fixNat p q | exact .fixDiag p q
  | fixUnique ρ hρ wf a e f =>
    cases test rfl
    intro Δ σ D h
    have body := a σ.lift D.wk (lift h)
    have loop := e σ D h
    have eq := f σ D h
    simp only [csubst, Names.outputs, ↓reduceIte, Names.inputs, subst_wk, lower, weak] at body
    simp only [csubst, ssubst_subst, RTm.subst, hide] at loop eq ⊢
    exact .fixUnique ρ hρ wf body loop eq
  | fixSim side a₁ a₂ a₃ a₄ a₅ a₆ =>
    cases test rfl
    intro Δ σ D h
    have p := a₁ σ D h
    have q := a₂ σ D h
    have r := a₃ σ D h
    have f := a₅ σ D h
    have sq := a₆ σ D h
    simp only [Names.outputs, ↓reduceIte, subst_set, set, ssubst_subst, RTm.subst] at p q r f sq ⊢
    exact .fixSim side p q r (a₄ σ D h) f sq

end SSA.LabelHandoffs.Proofs
