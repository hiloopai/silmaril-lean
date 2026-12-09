module

public import Silmaril.Logic.Temporal.TLA.PassReference.Fairness.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.Fairness
import Silmaril.Logic.Temporal.TLA.Thms

/-! # A certified compiled fairness formula is the reference formula

For every resolved input, compiled form and interpretation, not only for
fixtures, on the admitted shape `Safe /\ WF_e(A)` or `Safe /\ SF_e(A)`:

* `FairInput.certifies_toFormula`: a compiled form the check accepts is, as a
  Core formula, exactly `fairSpec` of the input's reference meanings of `Init`,
  `Next`, the box subscript, `A` and the fairness subscript, with the parsed
  fairness kind.
* `CertifiedFair.toFormula_eq`: a compiled formula certified against a
  registry and definition is `denoteFair` of that registry and definition.
* `fairSpec_sat_iff`: satisfaction of the reference formula, spelled out: the
  safety part, and the fairness premise on `fairEnabled` (some successor is
  an `A` step that changes the subscript) forcing recurrent `fairStep`s.
  `fairEnabled_raw` is the one direction that holds between this test and the
  raw `ENABLED A`.
* `CertifiedFair.sat_iff`: the two above composed, for a certified compiled
  formula.
* `fairSpec_strong_weak`: `SF` implies `WF` on the same parts.
* `lowerFairCertified_fst`: the certified entry point returns exactly the
  compiled result of `DataElab.Temporal.lowerFormula`, certificate or not.

The parser, the resolver, the level check, the compiled lowering and any
exporter are not proved here. The certificate reads their outputs. -/

public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

theorem FairInput.certifies_toFormula {input : FairInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation action fairObservation,
      input.denoteParts I.data I.booleans rigid =
        some (init, next, observation, action, fairObservation) ∧
      form.toFormula I rigid = fairSpec I.booleans input.kind init next observation action fairObservation :=
  Proofs.Logic.Temporal.TLA.PassReference.Fairness.certifies_toFormula I rigid certified

theorem CertifiedFair.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFair registry signature id) :
    ∃ init next observation action fairObservation,
      certified.input.denoteParts I.data I.booleans rigid =
        some (init, next, observation, action, fairObservation) ∧
      denoteFair I.data I.booleans rigid registry id =
        some (fairSpec I.booleans certified.input.kind init next observation action fairObservation) ∧
      certified.formula.toFormula I rigid =
        fairSpec I.booleans certified.input.kind init next observation action fairObservation :=
  Proofs.Logic.Temporal.TLA.PassReference.Fairness.toFormula_eq I rigid certified

/-- `WF_e(A)` (`SF_e(A)`): if `⟨A⟩_e` is enabled from some point on
(infinitely often), then `⟨A⟩_e` steps recur. -/
theorem fairClause_sat_iff (B : Booleans V) (kind : Surface.Fairness) (action : Meaning V)
    (observation : List (Meaning V)) (σ : Behavior (BindingId → V)) :
    (fairClause B kind action observation).Sat σ ↔
      (fairPremise kind fun j => fairEnabled B action observation (σ j)) →
        ∀ i, ∃ j, i ≤ j ∧ fairStep B action observation (σ j) (σ (j + 1)) :=
  Proofs.Logic.Temporal.TLA.PassReference.Fairness.fairClause_sat_iff B kind action observation σ

theorem fairSpec_sat_iff (B : Booleans V) (kind : Surface.Fairness) (init next : Meaning V)
    (observation : List (Meaning V)) (action : Meaning V) (fairObservation : List (Meaning V))
    (σ : Behavior (BindingId → V)) :
    (fairSpec B kind init next observation action fairObservation).Sat σ ↔
      (safety B init next observation).Sat σ ∧
        ((fairPremise kind fun j => fairEnabled B action fairObservation (σ j)) →
          ∀ i, ∃ j, i ≤ j ∧ fairStep B action fairObservation (σ j) (σ (j + 1))) :=
  Proofs.Logic.Temporal.TLA.PassReference.Fairness.fairSpec_sat_iff B kind init next observation action
    fairObservation σ

/-- `fairEnabled` is the Core `ENABLED ⟨A⟩_e`. -/
theorem fairEnabled_iff (B : Booleans V) (action : Meaning V) (observation : List (Meaning V))
    (s : BindingId → V) :
    fairEnabled B action observation s ↔
      (Action.angle (fun s t => B.holds (action s t)) (subscriptValue observation)).enabled s :=
  Iff.rfl

/-- The nonstuttering test implies the raw `ENABLED A`; the converse fails when
every `A` successor keeps the subscript. -/
theorem fairEnabled_raw {B : Booleans V} {action : Meaning V} {observation : List (Meaning V)}
    {s : BindingId → V} (h : fairEnabled B action observation s) : ∃ t, B.holds (action s t) :=
  let ⟨t, step, _⟩ := h
  ⟨t, step⟩

theorem CertifiedFair.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFair registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation action fairObservation,
      certified.input.denoteParts I.data I.booleans rigid =
        some (init, next, observation, action, fairObservation) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        (safety I.booleans init next observation).Sat σ ∧
          ((fairPremise certified.input.kind fun j => fairEnabled I.booleans action fairObservation (σ j)) →
            ∀ i, ∃ j, i ≤ j ∧ fairStep I.booleans action fairObservation (σ j) (σ (j + 1)))) :=
  Proofs.Logic.Temporal.TLA.PassReference.Fairness.sat_iff I rigid certified σ

theorem fairSpec_strong_weak {B : Booleans V} {init next : Meaning V} {observation : List (Meaning V)}
    {action : Meaning V} {fairObservation : List (Meaning V)} {σ : Behavior (BindingId → V)}
    (h : (fairSpec B .strong init next observation action fairObservation).Sat σ) :
    (fairSpec B .weak init next observation action fairObservation).Sat σ :=
  Proofs.Logic.Temporal.TLA.PassReference.Fairness.fairSpec_strong_weak h

theorem CertifiedFair.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedFair registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerFairCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerFairCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerFairCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

end Silmaril.Logic.Temporal.TLA.PassReference
