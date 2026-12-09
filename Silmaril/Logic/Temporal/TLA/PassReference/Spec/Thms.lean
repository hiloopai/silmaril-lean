module

public import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.Spec
import Silmaril.Logic.Temporal.TLA.Thms

/-! # A certified compiled safety formula is the reference formula

For every resolved input, compiled form and interpretation, not only for
fixtures:

* `Input.checkPredicate_denote` (by construct): a compiled predicate that the
  check accepts against a shape evaluates to the shape's reference meaning at
  every rigid assignment, pair of flexible assignments and witness
  assignment, given that the definition expansion it relies on is sound.
* `SpecInput.checkDefinition_denote`: the same for a module definition,
  expanding nested definitions up to the fuel.
* `Input.checkObservation_denote`: the same for a compiled observation,
  component by component.
* `SpecInput.certifies_toFormula`: a compiled form the check accepts is, as a
  Core formula, exactly `safety` of the input's reference meanings of `Init`,
  `Next` and the subscript.
* `CertifiedSpec.toFormula_eq`: a compiled formula certified against a
  registry and definition is `denoteSpec` of that registry and definition.
* `lowerSpecCertified_fst`: the certified entry point returns exactly the
  compiled result of `DataElab.Temporal.lowerFormula`, certificate or not.

The reference `safety` formula is read through Core laws: `safety_sat_iff`
(initial state and box-action steps), `safety_sat_iff_spec` (the Core
`Formula.spec` with a trivial liveness part), `safety_invariant` (the Core
invariance rule) and `CertifiedSpec.sat_stutterInvariant` (stuttering).

The parser, the resolver, the level check and the compiled lowering are not
proved here. The certificate reads their outputs. -/

public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

theorem Input.checkPredicate_denote (input : Input)
    {expand : BindingId → DataElab.Temporal.Predicate signature → Bool}
    {meanings : BindingId → Option (Meaning V)}
    (sound : ∀ id p, expand id p = true →
      ∃ meaning, meanings id = some meaning ∧ PredicateEvaluates I rigid p meaning)
    (shape : Shape) {site : Site} {p : DataElab.Temporal.Predicate signature}
    (checked : input.checkPredicate expand site shape p = true) :
    ∃ meaning, input.denotePredicate I.data I.booleans rigid meanings site shape = some meaning ∧
      PredicateEvaluates I rigid p meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.Spec.checkPredicate_denote I rigid input sound shape checked

theorem SpecInput.checkDefinition_denote (input : SpecInput) (fuel : Nat) (id : BindingId)
    {p : DataElab.Temporal.Predicate signature} (checked : input.checkDefinition fuel id p = true) :
    ∃ meaning, input.denoteDefinition I.data I.booleans rigid fuel id = some meaning ∧
      PredicateEvaluates I rigid p meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.Spec.checkDefinition_denote I rigid input fuel id p checked

theorem Input.checkObservation_denote (input : Input) (subscript : List (Site × Shape))
    {observation : DataElab.Temporal.Observation signature}
    (checked : input.checkObservation subscript observation = true) :
    ∃ meanings, input.denoteObservation I.data I.booleans rigid subscript = some meanings ∧
      ∀ witnesses s, observation.map (fun e => e.eval I rigid witnesses s s) =
        meanings.map fun meaning => meaning s s :=
  Proofs.Logic.Temporal.TLA.PassReference.Spec.checkObservation_denote I rigid input subscript observation
    checked

theorem SpecInput.certifies_toFormula {input : SpecInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation, input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      form.toFormula I rigid = safety I.booleans init next observation :=
  Proofs.Logic.Temporal.TLA.PassReference.Spec.certifies_toFormula I rigid certified

theorem CertifiedSpec.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpec registry signature id) :
    ∃ init next observation, certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      denoteSpec I.data I.booleans rigid registry id = some (safety I.booleans init next observation) ∧
      certified.formula.toFormula I rigid = safety I.booleans init next observation :=
  Proofs.Logic.Temporal.TLA.PassReference.Spec.toFormula_eq I rigid certified

theorem CertifiedSpec.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpec registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerSpecCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerSpecCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerSpecCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

/-- The Boolean connectives on `B.ofProp` values are the propositional ones,
so reference meanings built from `=` read as propositions. -/
theorem eval_ofProp (B : Booleans V) (op : Logic) (p q : Prop) :
    op.eval B (B.ofProp p) (B.ofProp q) = B.ofProp (op.holds p q) :=
  Proofs.Logic.Temporal.TLA.PassReference.Spec.eval_ofProp B op p q

/-- `Init` at the first state, and each step a `Next` step or one that keeps
every subscript component's value. -/
theorem safety_sat_iff (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (σ : Behavior (BindingId → V)) :
    (safety B init next observation).Sat σ ↔
      B.holds (init (σ 0) (σ 0)) ∧ ∀ j, B.holds (next (σ j) (σ (j + 1))) ∨
        observation.map (fun meaning => meaning (σ (j + 1)) (σ (j + 1))) =
          observation.map fun meaning => meaning (σ j) (σ j) :=
  Proofs.Logic.Temporal.TLA.PassReference.Spec.safety_sat_iff B init next observation σ

theorem safety_sat_iff_spec (B : Booleans V) (init next : Meaning V) (observation : List (Meaning V))
    (σ : Behavior (BindingId → V)) :
    (safety B init next observation).Sat σ ↔
      (Formula.spec (fun s => B.holds (init s s)) (fun s t => B.holds (next s t))
        (fun s => observation.map fun meaning => meaning s s) (.state fun _ => True)).Sat σ :=
  Proofs.Logic.Temporal.TLA.PassReference.Spec.safety_sat_iff_spec B init next observation σ

/-- The Core invariance rule, read on the reference formula. -/
theorem safety_invariant {B : Booleans V} {init next : Meaning V} {observation : List (Meaning V)}
    {P : (BindingId → V) → Prop} (initial : ∀ s, B.holds (init s s) → P s)
    (preserve : ∀ s t, P s → (Action.bracket (fun s t => B.holds (next s t))
      (fun s => observation.map fun meaning => meaning s s)) s t → P t) :
    (safety B init next observation).Entails (.always (.state P)) :=
  Proofs.Logic.Temporal.TLA.PassReference.Spec.safety_invariant initial preserve

end Silmaril.Logic.Temporal.TLA.PassReference
