module

public import Silmaril.SSA.BaseInsertion.Signature.VectorRules.Defs

/-! # Lift base derivations to region grades with a fourth flag

For Neel Krishnaswami's *ssa-v2*, §1.5. See `NOTICES/KrishnaswamiSSA`.
At abort and bottom, weaken the unit grade to drop the extra promise.
All other rules can use the unmarked continuation grade directly.
-/

public section
noncomputable section
namespace SSA.BaseInsertion.Signature.Proofs
open Ref BaseStructure
variable {N : Type} [DecidableEq N] [Infinite N]

set_option maxHeartbeats 2400000 in
private theorem add_flag {S : Specs (model N)} {c j}
    (h : Step S (effects N) (fun i => Der S (realEffects N) (unmarked i)) c j) :
    Der S (realEffects N) (unmarked j) := by
  cases h with
  | subEffectReg d h => exact .subEffectReg d ⟨h, id⟩
  | @lam m Γ _ _ _ _ _ ε d => exact .lam (𝓔 := realEffects N) (ε := (ε, false)) d
  | thenReg d δ => exact .thenReg (𝓔 := realEffects N) d (δ, false)
  | roInv d ht F G δ => exact .roInv (𝓔 := realEffects N) d ht F G (δ, false)
  | bot => exact .subEffectReg .bot ⟨Fx.le_refl _, fun _ => rfl⟩
  | abort v => exact .subEffectReg (.abort v) ⟨Fx.le_refl _, fun _ => rfl⟩
  | @op _ _ _ _ _ v e _ _ ε d => exact .op (𝓔 := realEffects N) (ε := (ε, false)) v e d
  | @opFresh _ _ _ _ _ v e _ _ ε h d => exact .opFresh (𝓔 := realEffects N) (ε := (ε, false)) v e h d
  | @case _ _ _ _ _ _ _ _ _ _ ε η d e =>
    exact .case (𝓔 := realEffects N) (ε := (ε, false)) (ε' := (η, false)) d e
  | @inhale _ _ _ _ _ _ _ ε d => exact .inhale (𝓔 := realEffects N) (ε := (ε, false)) d
  | @exhale _ _ _ _ _ _ _ _ ε e h d => exact .exhale (𝓔 := realEffects N) (ε := (ε, false)) e h d
  | @observe _ _ _ _ _ _ _ _ ε e h d => exact .observe (𝓔 := realEffects N) (ε := (ε, false)) e h d
  | @new _ _ _ _ _ _ ε d => exact .new (𝓔 := realEffects N) (ε := (ε, false)) d
  | @par _ _ _ _ _ _ _ _ _ _ _ _ _ ε η τ a b ha hb d =>
    exact .par (𝓔 := realEffects N) (ε₁ := (ε, false)) (ε₂ := (η, false)) (ε := (τ, false)) a b ha hb d
  | @inhaleTotal _ _ _ _ _ _ _ ε h d => exact .inhaleTotal (𝓔 := realEffects N) (ε := (ε, false)) h d
  | @refillTotal _ _ _ _ _ _ _ _ _ ε e h r d => exact .refillTotal (𝓔 := realEffects N) (ε := (ε, false)) e h r d
  | @newInhaleTotal _ _ _ _ _ _ _ ε h d => exact .newInhaleTotal (𝓔 := realEffects N) (ε := (ε, false)) h d
  | _ =>
    simp only [unmarked] at *
    rule_by_tag SSA.Ref.Der <;> first | assumption | exact (Fx.none, false)

theorem unmarked_der {S : Specs (model N)} {j} (d : Der S (effects N) j) :
    Der S (realEffects N) (unmarked j) :=
  induction_step (fun _ _ _ h => add_flag (step_mono (fun _ v => v.2) h)) (toOn d)

end SSA.BaseInsertion.Signature.Proofs
