module

public import Silmaril.SSA.BaseInsertion.Signature.VectorRules.Defs

/-! # Projection of richer region grades under §1.5 of Neel Krishnaswami’s *ssa-v2*

See `NOTICES/KrishnaswamiSSA`. -/

public section
noncomputable section
namespace SSA.BaseInsertion.Signature.Proofs
open Ref BaseStructure
variable {N : Type} [DecidableEq N] [Infinite N] {E : EffAlg (model N)}

set_option maxHeartbeats 2000000 in
private theorem project_step (l : FlagLaws E) {X : Judg (model N) (effects N) → Prop} {c j}
    (h : Step (specs N) E (fun i => X (flags i)) c j) :
    Step (specs N) (effects N) X c (flags j) := by
  cases h with
  | subEffectReg _ d => exact .subEffectReg (by assumption) (E.fx_le d)
  | @lam m Γ _ _ _ _ _ ε d => exact .lam (𝓔 := effects N) (ε := E.fx ε) d
  | thenReg d δ =>
    simp only [flags, l.seq]
    exact .thenReg (𝓔 := effects N) d (E.fx δ)
  | roInv d ht F G δ =>
    simp only [flags, l.seq]
    exact .roInv (𝓔 := effects N) d ht F G (E.fx δ)
  | _ =>
    simp only [flags, l.wk, l.seq, l.join, l.one, l.act, l.inhale, l.exhale, l.observe, l.new, l.par] at *
    rule_by_tag SSA.BaseStructure.Step <;> first | assumption | exact Fx.none

open FreshRefill
variable {Γ : Ctx sig}

theorem standardFlags : FlagLaws (effects N) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lift_flags (l : FlagLaws E) (n : ℕ) (e : E.E Γ) : E.fx (liftGrade E n e) = E.fx e := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih => exact (ih _).trans (l.wk _)

theorem new_flags (l : FlagLaws E) (n : ℕ) (e : E.E Γ) :
    E.fx (newInhaleGrade E n e) = grade n (Fx.none.both (E.fx e)) := by
  induction n with
  | zero => simp only [newInhaleGrade, grade, l.seq, l.inhale]
  | succ n ih => simp only [newInhaleGrade, grade, l.seq, l.new, ih]

theorem lift_fixed (n : ℕ) (e : (effects N).E Γ) :
    liftGrade (effects N) (Γ := Γ) n e = e := lift_flags standardFlags n e

theorem new_fixed (n : ℕ) (e : (effects N).E Γ) :
    newInhaleGrade (effects N) (Γ := Γ) n e = grade n (Fx.none.both e) := new_flags standardFlags n e

theorem project (l : FlagLaws E) {j : Judg (model N) E} (d : Graded j) : WithVectors (flags j) := by
  induction d with
  | infer d _ ih => exact .infer (project_step l (step_mono ih d)) (fun _ h => h)
  | equation h _ _ a b => exact .equation h a b
  | @total Γ k A n L F P ε r h _ ih =>
    simp only [flags, l.wk, lift_flags l] at ih
    simp only [flags, new_flags l]
    erw [← new_fixed (N := N) (Γ := Γ) n (E.fx ε)]
    refine .total (E := effects N) (ε := E.fx ε) h ?_
    erw [lift_fixed (N := N) (Γ := Γ)]
    exact ih
  | cancel h p _ _ a b => exact .cancel h p a b
  | replace p q _ hn _ _ c a b => exact .replace p q c hn a b
  | meet _ _ a b => exact .meet a b
  | hide _ a => exact .hide a

theorem flags_wk (l : FlagLaws E) (A : sig.Ty) (i : Judg (model N) E) :
    flags (wk A i) = wk A (flags i) := by
  cases i <;> simp only [wk, flags, l.wk]
  rfl

end SSA.BaseInsertion.Signature.Proofs
