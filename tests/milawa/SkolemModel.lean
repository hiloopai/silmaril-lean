module

import Silmaril.Logic.Milawa.Admission.Skolem.Thms
import Silmaril.Logic.Milawa.Admission.Extension.Thms
import Silmaril.Logic.Milawa.InitialTheory.Thms
meta import Silmaril.Logic.Milawa.Admission.Skolem.Defs
meta import Silmaril.Logic.Milawa.InitialTheory.Defs

open Silmaril.Milawa Silmaril.Milawa.Admission

private def witness : SkolemEvent :=
  let body := Object.cons (.symbol "EQUAL") (.cons (.symbol "PROOF") (.cons (.symbol "X") .nil))
  ⟨"WIT", "PROOF", ["X"], body, .call "EQUAL" (.ofList [.var "PROOF", .var "X"])⟩

private def reflexive : Formula := .pequal (.var "X") (.var "X")

private def initial : State :=
  ⟨{ arities := [("EQUAL", 2)], axioms := [reflexive], theorems := [reflexive] }, []⟩

private def fallback : Interpretation := fun _ _ => .nat 17

private def prior : Interpretation := InitialTheory.interpretation fallback

private theorem initialModel : initial.ValidModel prior :=
  ⟨by simp [initial, Context.Valid, reflexive, Formula.Valid, Formula.holds],
    InitialTheory.base_compatible fallback, InitialTheory.ordinal_compatible fallback⟩

private theorem conservative {next : State} (checked : witness.admit initial = .ok next) :
    witness.Conservative initial next prior :=
  witness.admit_conservative initialModel (by decide) checked

-- The exact interpreted body forces the selected object to equal the argument.
example {next : State} (checked : witness.admit initial = .ok next) (x : Object) :
    witness.extend prior "WIT" [x] = x := by
  have result := conservative checked
  let updated := witness.extend prior
  have body (p : Object) : witness.WitnessHolds updated [x] p ↔ p = x := by
    change witness.extend prior "EQUAL" [p, x] ≠ .nil ↔ p = x
    rw [result.preservesCall "EQUAL" _ (.inl (by decide))]
    change Object.ofBool (decide (p = x)) ≠ .nil ↔ p = x
    by_cases eq : p = x <;> simp [eq, Object.ofBool, Object.nil]
  have existsWitness : ∃ p, witness.WitnessHolds updated [x] p := ⟨x, (body x).mpr rfl⟩
  exact (body _).mp (result.realizes [x] rfl existsWitness)

-- A call outside the new arity continues to use the original interpretation.
example {next : State} (checked : witness.admit initial = .ok next) :
    witness.extend prior "WIT" [] = .nat 17 :=
  (conservative checked).preservesCall "WIT" [] (.inr (by decide))

example (x : Object) :
    let emptyBody := { witness with rawBody := .nil, body := .quote .nil }
    emptyBody.chooseWitness prior [x] = prior witness.name [x] := by
  classical
  simp [SkolemEvent.chooseWitness, SkolemEvent.WitnessHolds, Term.eval]

-- Extraction of the executable state erases the witness model.
private def checkedModel : Except String {state : State // state.HasModel} :=
  match accepted : witness.admit initial with
  | .error reason => .error reason
  | .ok next =>
    if fresh : witness.freshSignature initial then
      .ok ⟨next, witness.admit_hasModel ⟨prior, initialModel⟩ fresh accepted⟩
    else .error "unexpected freshness failure"

#guard match checkedModel with
  | .ok next => next.val.context.arities.lookup "WIT" == some 1 &&
      next.val.context.axioms == witness.witnessAxiom :: initial.context.axioms &&
      next.val.context.theorems == initial.context.theorems
  | .error _ => false

-- An inactive reference in a stored formula rules out a conservative assignment.
#guard !witness.freshSignature { initial with
  context := { initial.context with axioms := [witness.witnessAxiom] } }

#guard !witness.freshSignature { initial with
  context := { initial.context with theorems := [witness.witnessAxiom] } }

#guard !witness.freshSignature { initial with definitions := [("WIT", .reserved)] }

#guard !witness.freshSignature { initial with
  context := { initial.context with arities := [("WIT", 2)] } }

-- A fresh signature also needs actual source admission of the body in the old arities.
#guard
  let rawBody := Object.cons (.symbol "WIT") (.cons (.symbol "PROOF") .nil)
  let self := { witness with rawBody, body := .call "WIT" (.ofList [.var "PROOF"]) }
  self.freshSignature initial &&
    match self.admit initial with
    | .error "witness body has invalid syntax or prior arity" => true
    | _ => false

#print axioms DefineEvent.admit_duplicate_model
#print axioms SkolemEvent.chooseWitness
#print axioms SkolemEvent.extend_preserves_prior_language
#print axioms SkolemEvent.admit_conservative
#print axioms SkolemEvent.admit_hasModel
