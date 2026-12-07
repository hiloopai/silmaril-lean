module

public import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
public import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecApply
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecApply.Operands
import Silmaril.Logic.Temporal.TLA.Thms

/-! # A certified compiled safety formula with direct calls is the reference formula

For every resolved input, compiled form and interpretation of
`Init /\ [][Next]_sub` whose named bodies may apply first-order definitions
directly:

* `SpecApplyInput.checkBody_denote` (by construct): a fragment leaf through
  `Input.checkPredicate_denote`, a direct call through
  `CallScope.checkCall_denote` (the checked exact-arity application of
  `FairApply`, all parameters bound at once to the actuals' call-site
  meanings), and the resolved `\lnot` and binary Boolean operators.
* `SpecApplyInput.checkDefinition_denote`: the same for a nullary module
  definition, expanding nested definitions up to the fuel.
* `SpecApplyInput.certifies_toFormula`, `CertifiedSpecApply.toFormula_eq` and
  `CertifiedSpecApply.sat_iff`: a certified compiled form is, as a Core
  formula, exactly `safety` of the reference meanings of `Init`, `Next` and the
  subscript.
* The `Spec` API: `SpecApplyInput.certifies_of_spec` and
  `SpecApplyInput.denoteParts_of_spec` (a fragment body is one leaf, so the
  `Spec` check implies this check with the same meanings),
  `CertifiedSpec.toApply` and `CertifiedSpec.denoteSpecApply_eq`.
* Calls as operands (`SpecCallInput`, `Init` and `Next` each a name or a
  direct call): `SpecCallInput.checkOperand_denote`, `certifies_toFormula`,
  `CertifiedSpecCall.toFormula_eq`, `sat_iff`, `sat_stutterInvariant` and
  `lowerSpecCallCertified_fst`, with the unchanged `safety`;
  `SpecCallInput.denoteOperand_call_state` (an `Init` call, whose callee must
  be state-level, means a state function); and the `SpecApply` API:
  `SpecCallInput.ofRegistry_of_apply`, `certifies_ofApply`,
  `denoteParts_ofApply`, `CertifiedSpecApply.toCall` and
  `CertifiedSpecApply.denoteSpecCall_eq`.

The parser, the resolver, the level check and the compiled lowering are not
proved here. -/

public section

namespace Silmaril.Logic.Temporal.TLA.PassReference

open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

theorem SpecApplyInput.checkBody_denote (input : SpecApplyInput) (body : Input)
    {expand : BindingId → DataElab.Temporal.Predicate signature → Bool}
    {meanings : BindingId → Option (Meaning V)}
    (sound : ∀ id p, expand id p = true →
      ∃ meaning, meanings id = some meaning ∧ PredicateEvaluates I rigid p meaning)
    (shape : CallBody) {site : Site} {p : DataElab.Temporal.Predicate signature}
    (checked : input.checkBody body expand site shape p = true) :
    ∃ meaning, input.denoteBody I.data I.booleans rigid body meanings site shape = some meaning ∧
      PredicateEvaluates I rigid p meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.checkBody_denote I rigid input body sound shape checked

theorem SpecApplyInput.checkDefinition_denote (input : SpecApplyInput) (fuel : Nat) (id : BindingId)
    {p : DataElab.Temporal.Predicate signature} (checked : input.checkDefinition fuel id p = true) :
    ∃ meaning, input.denoteDefinition I.data I.booleans rigid fuel id = some meaning ∧
      PredicateEvaluates I rigid p meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.checkDefinition_denote I rigid input fuel id p checked

/-- A direct call in a body means `CallScope.denoteCall` in the body's scope. -/
theorem SpecApplyInput.denoteBody_call {ops : DataOperations V} {B : Booleans V} (input : SpecApplyInput)
    (body : Input) (expand : BindingId → Option (Meaning V)) (site : Site) (callee : BindingId)
    (arguments : List (Site × Shape)) :
    input.denoteBody ops B rigid body expand site (.call callee arguments) =
      (input.scope body).denoteCall ops B rigid callee arguments := rfl

theorem SpecApplyInput.certifies_toFormula {input : SpecApplyInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation, input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      form.toFormula I rigid = PassReference.safety I.booleans init next observation :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.certifies_toFormula I rigid certified

theorem CertifiedSpecApply.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecApply registry signature id) :
    ∃ init next observation, certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      denoteSpecApply I.data I.booleans rigid registry id = some (safety I.booleans init next observation) ∧
      certified.formula.toFormula I rigid = safety I.booleans init next observation :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.toFormula_eq I rigid certified

/-- `Init` at the first state, and each step a `Next` step or one that keeps
every subscript component's value. -/
theorem CertifiedSpecApply.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecApply registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation, certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        I.booleans.holds (init (σ 0) (σ 0)) ∧ ∀ j, I.booleans.holds (next (σ j) (σ (j + 1))) ∨
          observation.map (fun meaning => meaning (σ (j + 1)) (σ (j + 1))) =
            observation.map fun meaning => meaning (σ j) (σ j)) := by
  obtain ⟨init, next, observation, parts, _, equal⟩ := certified.toFormula_eq I rigid
  exact ⟨init, next, observation, parts, by rw [equal]; exact safety_sat_iff _ _ _ _ σ⟩

theorem CertifiedSpecApply.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecApply registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerSpecApplyCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerSpecApplyCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerSpecApplyCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

/-! ## The `Spec` API -/

/-- The `Spec` check implies this check of the same compiled form. -/
theorem SpecApplyInput.certifies_of_spec (input : SpecApplyInput) {form : DataElab.Temporal.Form signature}
    (h : input.safety.certifies form = true) : input.certifies form = true :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.certifies_of_spec input h

/-- Where `Spec` has reference meanings, they are the meanings here. -/
theorem SpecApplyInput.denoteParts_of_spec {ops : DataOperations V} {B : Booleans V} (input : SpecApplyInput)
    {parts : Meaning V × Meaning V × List (Meaning V)}
    (h : input.safety.denoteParts ops B rigid = some parts) : input.denoteParts ops B rigid = some parts :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.denoteParts_of_spec rigid input h

/-- A `Spec` certificate, as a certificate of this module for the same compiled formula. -/
@[expose] def CertifiedSpec.toApply {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpec registry signature id) : CertifiedSpecApply registry signature id :=
  ⟨certified.formula, .ofSpec registry certified.input, by simp [SpecApplyInput.ofRegistry, certified.selected],
    SpecApplyInput.certifies_of_spec _ certified.certified⟩

theorem CertifiedSpec.toApply_formula {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpec registry signature id) : certified.toApply.formula = certified.formula := rfl

/-- Where `Spec` certifies a definition, this module's reference formula of that
definition is the `Spec` reference formula. -/
theorem CertifiedSpec.denoteSpecApply_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpec registry signature id) :
    denoteSpecApply I.data I.booleans rigid registry id = denoteSpec I.data I.booleans rigid registry id := by
  obtain ⟨init, next, observation, parts, spec, -⟩ := certified.toFormula_eq I rigid
  rw [spec]
  simp [denoteSpecApply, SpecApplyInput.ofRegistry, certified.selected, SpecApplyInput.denote,
    SpecApplyInput.denoteParts_of_spec rigid (.ofSpec registry certified.input) parts]

/-! ## Calls as the specification's operands -/

theorem SpecCallInput.checkOperand_denote (input : SpecCallInput) (state : Bool) (operand : FairApplyAction)
    {p : DataElab.Temporal.Predicate signature} (checked : input.checkOperand state operand p = true) :
    ∃ meaning, input.denoteOperand I.data I.booleans rigid state operand = some meaning ∧
      PredicateEvaluates I rigid p meaning :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.Operands.checkOperand_denote I rigid input state operand checked

/-- An operand call means `CallScope.denoteCall` in the scope of the selected
definition; as `Init`, only when the callee is state-level. -/
theorem SpecCallInput.denoteOperand_call {ops : DataOperations V} {B : Booleans V} (input : SpecCallInput)
    (state : Bool) (callee : BindingId) (arguments : List (Site × Shape)) :
    input.denoteOperand ops B rigid state (.call callee arguments) =
      if !state || input.scope.stateCallee callee then input.scope.denoteCall ops B rigid callee arguments
      else none := rfl

/-- A call admitted as `Init` means a state function. -/
theorem SpecCallInput.denoteOperand_call_state {ops : DataOperations V} {B : Booleans V} (input : SpecCallInput)
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V}
    (h : input.denoteOperand ops B rigid true (.call callee arguments) = some meaning) :
    ∀ current next next', meaning current next = meaning current next' :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.Operands.denoteOperand_call_state rigid input h

theorem SpecCallInput.certifies_toFormula {input : SpecCallInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation, input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      form.toFormula I rigid = PassReference.safety I.booleans init next observation :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.Operands.certifies_toFormula I rigid certified

theorem CertifiedSpecCall.toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCall registry signature id) :
    ∃ init next observation, certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      denoteSpecCall I.data I.booleans rigid registry id = some (safety I.booleans init next observation) ∧
      certified.formula.toFormula I rigid = safety I.booleans init next observation :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.Operands.toFormula_eq I rigid certified

/-- `Init` at the first state, and each step a `Next` step or one that keeps
every subscript component's value. -/
theorem CertifiedSpecCall.sat_iff {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCall registry signature id) (σ : Behavior (BindingId → V)) :
    ∃ init next observation, certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      ((certified.formula.toFormula I rigid).Sat σ ↔
        I.booleans.holds (init (σ 0) (σ 0)) ∧ ∀ j, I.booleans.holds (next (σ j) (σ (j + 1))) ∨
          observation.map (fun meaning => meaning (σ (j + 1)) (σ (j + 1))) =
            observation.map fun meaning => meaning (σ j) (σ j)) := by
  obtain ⟨init, next, observation, parts, _, equal⟩ := certified.toFormula_eq I rigid
  exact ⟨init, next, observation, parts, by rw [equal]; exact safety_sat_iff _ _ _ _ σ⟩

theorem CertifiedSpecCall.sat_stutterInvariant {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCall registry signature id) :
    StutterInvariant (certified.formula.toFormula I rigid).Sat :=
  Formula.sat_stutterInvariant _

theorem lowerSpecCallCertified_fst (registry : CheckedRegistry) (externalLevels : Levels.ExternalLevels)
    (maxDepth : Nat) (id : BindingId) :
    (lowerSpecCallCertified registry externalLevels signature maxDepth id).map Prod.fst =
      DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id := by
  unfold lowerSpecCallCertified
  cases DataElab.Temporal.lowerFormula registry externalLevels signature maxDepth id <;> rfl

/-! ### The `SpecApply` API: named operands -/

/-- Every input `SpecApply` reads is read here, with named operands. -/
theorem SpecCallInput.ofRegistry_of_apply {registry : CheckedRegistry} {id : BindingId} {input : SpecApplyInput}
    (h : SpecApplyInput.ofRegistry registry id = some input) :
    SpecCallInput.ofRegistry registry id = some (.ofApply input) :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.Operands.ofRegistry_of_apply h

/-- With named operands, the check is `SpecApply`'s. -/
theorem SpecCallInput.certifies_ofApply (input : SpecApplyInput) (form : DataElab.Temporal.Form signature) :
    (SpecCallInput.ofApply input).certifies form = input.certifies form :=
  Proofs.Logic.Temporal.TLA.PassReference.SpecApply.Operands.certifies_ofApply input form

/-- With named operands, the reference meanings are `SpecApply`'s. -/
theorem SpecCallInput.denoteParts_ofApply {ops : DataOperations V} {B : Booleans V} (input : SpecApplyInput) :
    (SpecCallInput.ofApply input).denoteParts ops B rigid = input.denoteParts ops B rigid := rfl

/-- A `SpecApply` certificate, as a certificate here for the same compiled formula. -/
@[expose] def CertifiedSpecApply.toCall {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecApply registry signature id) : CertifiedSpecCall registry signature id :=
  ⟨certified.formula, .ofApply certified.input, SpecCallInput.ofRegistry_of_apply certified.selected,
    (SpecCallInput.certifies_ofApply _ _).trans certified.certified⟩

theorem CertifiedSpecApply.toCall_formula {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecApply registry signature id) : certified.toCall.formula = certified.formula := rfl

/-- Where `SpecApply` certifies a definition, the reference formula here is
the `SpecApply` reference formula. -/
theorem CertifiedSpecApply.denoteSpecCall_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecApply registry signature id) :
    denoteSpecCall I.data I.booleans rigid registry id = denoteSpecApply I.data I.booleans rigid registry id := by
  simp [denoteSpecCall, denoteSpecApply, SpecCallInput.ofRegistry_of_apply certified.selected,
    certified.selected, SpecCallInput.denote, SpecApplyInput.denote, SpecCallInput.denoteParts_ofApply]

end Silmaril.Logic.Temporal.TLA.PassReference
