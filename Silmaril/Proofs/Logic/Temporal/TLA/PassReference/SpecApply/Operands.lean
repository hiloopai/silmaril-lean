module

public import Silmaril.Logic.Temporal.TLA.PassReference.SpecApply.Defs
public import Silmaril.Logic.Temporal.TLA.PassReference.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecApply
import Silmaril.Logic.Temporal.TLA.PassReference.Spec.Thms
import Silmaril.Logic.Temporal.TLA.PassReference.FairApply.Thms
import Silmaril.Logic.Temporal.TLA.Thms

/-! # Calls as the operands of a safety specification

A checked operand (a name or a direct call) evaluates to its reference meaning;
a certified form is `safety` of the reference meanings; a state-level `Init`
call means a state function; and every `SpecApply` input is read here with
named operands, the same check and the same meanings. -/

public section

namespace Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecApply.Operands

open Silmaril.Logic.Temporal.TLA
open Silmaril.Logic.Temporal.TLA.PassReference
open Resolution DataElab

universe u

variable {V : Type u} {signature : ExternalSignature} (I : DataElab.Temporal.Interpretation V signature)
  (rigid : BindingId → V)

/-! ## Soundness -/

theorem checkOperand_denote (input : SpecCallInput) (state : Bool) :
    ∀ (operand : FairApplyAction) {p : DataElab.Temporal.Predicate signature},
      input.checkOperand state operand p = true →
      ∃ meaning, input.denoteOperand I.data I.booleans rigid state operand = some meaning ∧
        PredicateEvaluates I rigid p meaning
  | .named id, p, checked => by
    simp only [SpecCallInput.checkOperand] at checked
    exact SpecApply.checkDefinition_denote I rigid input.bodies _ id p checked
  | .call callee arguments, p, checked => by
    simp only [SpecCallInput.checkOperand, Bool.and_eq_true] at checked
    obtain ⟨gate, call⟩ := checked
    obtain ⟨meaning, denoted, evaluates⟩ := CallScope.checkCall_denote I rigid _ call
    exact ⟨meaning, by simp only [SpecCallInput.denoteOperand, gate, ite_true, denoted], evaluates⟩

theorem certifies_toFormula {input : SpecCallInput} {form : DataElab.Temporal.Form signature}
    (certified : input.certifies form = true) :
    ∃ init next observation, input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      form.toFormula I rigid = safety I.booleans init next observation := by
  unfold SpecCallInput.certifies at certified
  split at certified
  · rename_i p q obs
    simp only [Bool.and_eq_true] at certified
    obtain ⟨⟨ci, cn⟩, co⟩ := certified
    obtain ⟨init, hi, evi⟩ := checkOperand_denote I rigid input true input.init ci
    obtain ⟨next, hn, evn⟩ := checkOperand_denote I rigid input false input.next cn
    obtain ⟨observation, ho, evo⟩ := Input.checkObservation_denote I rigid input.spec _ co
    refine ⟨init, next, observation, by simp [SpecCallInput.denoteParts, hi, hn, ho], ?_⟩
    simp only [DataElab.Temporal.Form.toFormula, DataElab.Temporal.Form.toFormulaWith,
      DataElab.Temporal.Form.toFormulaIn, DataElab.Temporal.Form.binaryFormula, safety,
      DataElab.Temporal.Predicate.actionIn]
    congr
    · funext s; exact congrArg _ (evi s s _)
    · funext s t; exact congrArg _ (evn s t _)
    · funext s; exact evo _ s
  · cases certified

theorem toFormula_eq {registry : CheckedRegistry} {id : BindingId}
    (certified : CertifiedSpecCall registry signature id) :
    ∃ init next observation, certified.input.denoteParts I.data I.booleans rigid = some (init, next, observation) ∧
      denoteSpecCall I.data I.booleans rigid registry id = some (safety I.booleans init next observation) ∧
      certified.formula.toFormula I rigid = safety I.booleans init next observation := by
  obtain ⟨init, next, observation, hparts, heq⟩ := certifies_toFormula I rigid certified.certified
  refine ⟨init, next, observation, hparts, ?_, heq⟩
  simp [denoteSpecCall, certified.selected, SpecCallInput.denote, hparts]

/-! ## A state-level `Init` call -/

theorem mem_bindParameters {α : Type u} (home : Site) :
    ∀ (start : Nat) (values : List α) {entry : BindingId × α},
      entry ∈ bindParameters home start values → entry.2 ∈ values
  | _, [], _, h => by simp [bindParameters] at h
  | start, value :: values, entry, h => by
    simp only [bindParameters, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_bindParameters home (start + 1) values h)

/-- A call admitted as `Init` means a state function: its value does not
depend on the next state. -/
theorem denoteOperand_call_state {ops : DataOperations V} {B : Booleans V} (input : SpecCallInput)
    {callee : BindingId} {arguments : List (Site × Shape)} {meaning : Meaning V}
    (h : input.denoteOperand ops B rigid true (.call callee arguments) = some meaning) :
    ∀ current next next', meaning current next = meaning current next' := by
  simp only [SpecCallInput.denoteOperand, Bool.not_true, Bool.false_or] at h
  split at h
  · rename_i gate
    obtain ⟨functions, -, with_⟩ := CallScope.denoteCall_state rigid h
    obtain ⟨body, shape, found, hshape, denoted⟩ := CallScope.denoteCallWith_eq_some rigid |>.mp with_
    simp only [CallScope.stateCallee, found, hshape, Option.any_some] at gate
    refine Input.denote_state rigid body shape gate ?_ denoted
    intro entry mem current next next'
    obtain ⟨f, -, hf⟩ := List.mem_map.mp (mem_bindParameters body.home 0 _ mem)
    rw [← hf]
  · cases h

/-! ## Every `SpecApply` input, with named operands -/

theorem bind_named {α : Type} {read : Option α} {init next init' next' : BindingId} {value : α}
    (h : read.bind (fun value => some (init, next, value)) = some (init', next', value)) :
    read.bind (fun value => some (FairApplyAction.named init, FairApplyAction.named next, value)) =
      some (.named init', .named next', value) := by
  cases read <;> simp_all

theorem parts_of_spec {spec : Input} {init next : BindingId} {subscript : List (Site × Shape)}
    (h : SpecInput.parts spec = some (init, next, subscript)) :
    SpecCallInput.parts spec = some (.named init, .named next, subscript) := by
  unfold SpecInput.parts at h
  unfold SpecCallInput.parts
  split at h
  · rename_i initName nextName subscriptExpr hbody
    simp only [hbody]
    by_cases hop : spec.op (spec.home.child .body).path = some (.logic .and)
    · by_cases hbox : spec.target ((spec.home.child .body).child (.operand 1)).path =
          some (.builtin (.symbol .prefix "[]"))
      · simp only [hop, hbox] at h ⊢
        simp only [FairApplyInput.actionAt]
        cases hi : spec.target ((spec.home.child .body).child (.operand 0)).path <;>
          cases hn : spec.target ((((spec.home.child .body).child (.operand 1)).child (.operand 0)).child
            (.operand 0)).path <;> simp [hi, hn] at h ⊢
        cases subscriptExpr <;> simp only [Input.subscriptAt] at h ⊢ <;> exact bind_named h
      · simp [hop, hbox] at h
    · simp [hop] at h
  · cases h

theorem ofRegistry_of_apply {registry : CheckedRegistry} {id : BindingId} {input : SpecApplyInput}
    (h : SpecApplyInput.ofRegistry registry id = some input) :
    SpecCallInput.ofRegistry registry id = some (.ofApply input) := by
  simp only [SpecApplyInput.ofRegistry, SpecInput.ofRegistry, Option.map_eq_some_iff, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨safety, ⟨spec, hspec, ⟨init, next, subscript⟩, hparts, rfl⟩, rfl⟩ := h
  simp [SpecCallInput.ofRegistry, hspec, parts_of_spec hparts, SpecCallInput.ofApply, SpecApplyInput.ofSpec]

theorem bodies_ofApply (input : SpecApplyInput) : (SpecCallInput.ofApply input).bodies = input := rfl

theorem certifies_ofApply (input : SpecApplyInput) (form : DataElab.Temporal.Form signature) :
    (SpecCallInput.ofApply input).certifies form = input.certifies form := by
  unfold SpecCallInput.certifies SpecApplyInput.certifies
  split <;> rfl

theorem denoteParts_ofApply {ops : DataOperations V} {B : Booleans V} (input : SpecApplyInput) :
    (SpecCallInput.ofApply input).denoteParts ops B rigid = input.denoteParts ops B rigid := rfl

end Silmaril.Proofs.Logic.Temporal.TLA.PassReference.SpecApply.Operands
