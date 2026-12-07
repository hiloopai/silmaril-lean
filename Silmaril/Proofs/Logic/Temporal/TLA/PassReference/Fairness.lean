module

public import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Defs
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.Thms

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference.Fairness

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

theorem sameFairness_eq {a b : Surface.Fairness} (h : sameFairness a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem certifies_toFormula {input : FairInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation action fairObservation,
      input.denoteParts I.data I.booleans rigid =
        some (init, next, observation, action, fairObservation) ∧
      form.toFormula I rigid = fairSpec I.booleans input.kind init next observation action fairObservation := by
  unfold FairInput.certifies at certified
  split at certified
  · rename_i safe kind p obs
    simp only [Bool.and_eq_true] at certified
    obtain ⟨⟨⟨⟨_, ck⟩, cs⟩, ca⟩, co⟩ := certified
    obtain ⟨init, next, observation, hparts, hsafe⟩ := SpecInput.certifies_toFormula I rigid cs
    obtain ⟨action, ha, eva⟩ := SpecInput.checkDefinition_denote I rigid input.actions _ _ ca
    obtain ⟨fairObservation, ho, evo⟩ := Input.checkObservation_denote I rigid input.spec _ co
    refine ⟨init, next, observation, action, fairObservation,
      by simp [FairInput.denoteParts, hparts, ha, ho], ?_⟩
    show DataElab.Temporal.Form.binaryFormula .and (safe.toFormula I rigid)
      ((DataElab.Temporal.Form.fairness kind p obs).toFormula I rigid) = _
    rw [hsafe, ← sameFairness_eq ck]
    have hA : p.actionIn I rigid (fun _ => (Operations.base (fragment := .core) I.data).enum []) id =
        fun s t => I.booleans.holds (action s t) := by
      funext s t; exact congrArg _ (eva s t _)
    have hO : obs.evalIn I rigid (fun _ => (Operations.base (fragment := .core) I.data).enum []) id =
        subscriptValue fairObservation := by
      funext s; exact evo _ s
    cases kind <;>
      simp only [DataElab.Temporal.Form.toFormula, DataElab.Temporal.Form.toFormulaWith,
        DataElab.Temporal.Form.toFormulaIn, DataElab.Temporal.Form.binaryFormula, fairSpec, fairClause, hA, hO]
  · cases certified

theorem toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFair registry signature id) :
    ∃ init next observation action fairObservation,
      certified.input.denoteParts I.data I.booleans rigid =
        some (init, next, observation, action, fairObservation) ∧
      denoteFair I.data I.booleans rigid registry id =
        some (fairSpec I.booleans certified.input.kind init next observation action fairObservation) ∧
      certified.formula.toFormula I rigid =
        fairSpec I.booleans certified.input.kind init next observation action fairObservation := by
  obtain ⟨init, next, observation, action, fairObservation, hparts, heq⟩ :=
    certifies_toFormula I rigid certified.certified
  refine ⟨init, next, observation, action, fairObservation, hparts, ?_, heq⟩
  simp [denoteFair, certified.selected, FairInput.denote, hparts]

theorem fairClause_sat_iff (B : Booleans V) (kind : Surface.Fairness) (action : Meaning V)
    (observation : List (Meaning V)) (σ : Behavior (BindingId → V)) :
    (fairClause B kind action observation).Sat σ ↔
      (fairPremise kind fun j => fairEnabled B action observation (σ j)) →
        ∀ i, ∃ j, i ≤ j ∧ fairStep B action observation (σ j) (σ (j + 1)) := by
  cases kind <;>
    simp only [fairClause, fairPremise, Formula.Sat, Formula.holds_weakFair, Formula.holds_strongFair,
      Nat.zero_le, true_and, true_implies, fairEnabled, fairStep, Action.enabled, Action.angle,
      Action.unchanged, Action.prime, Action.current]

theorem fairSpec_sat_iff (B : Booleans V) (kind : Surface.Fairness) (init next : Meaning V)
    (observation : List (Meaning V)) (action : Meaning V) (fairObservation : List (Meaning V))
    (σ : Behavior (BindingId → V)) :
    (fairSpec B kind init next observation action fairObservation).Sat σ ↔
      (safety B init next observation).Sat σ ∧
        ((fairPremise kind fun j => fairEnabled B action fairObservation (σ j)) →
          ∀ i, ∃ j, i ≤ j ∧ fairStep B action fairObservation (σ j) (σ (j + 1))) := by
  rw [← fairClause_sat_iff]
  rfl

theorem sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFair registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation action fairObservation,
      certified.input.denoteParts I.data I.booleans rigid =
        some (init, next, observation, action, fairObservation) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ((fairPremise certified.input.kind fun j => fairEnabled I.booleans action fairObservation (σ j)) →
            ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans action fairObservation (σ j) (σ (j + 1)))) := by
  obtain ⟨init, next, observation, action, fairObservation, parts, _, equal⟩ := toFormula_eq I rigid certified
  exact ⟨init, next, observation, action, fairObservation, parts, by
    rw [equal]; exact fairSpec_sat_iff _ _ _ _ _ _ _ σ⟩

theorem fairSpec_strong_weak {B : Booleans V} {init next : Meaning V} {observation : List (Meaning V)}
    {action : Meaning V} {fairObservation : List (Meaning V)} {σ : Behavior (BindingId → V)}
    (h : (fairSpec B .strong init next observation action fairObservation).Sat σ) :
    (fairSpec B .weak init next observation action fairObservation).Sat σ :=
  ⟨h.1, Formula.strongFair_implies_weakFair _ _ σ 0 h.2⟩

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference.Fairness
