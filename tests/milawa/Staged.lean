module

import Silmaril.Logic.Milawa.Thms
import Silmaril.Logic.Milawa.Staged.Thms
import all Silmaril.ProofFormats.Milawa.Defs
meta import Silmaril.ProofFormats.Milawa.Defs

open Silmaril.Milawa Silmaril.Milawa.Staged

private def rejectName := "SLICE.REJECTING-PROOFP"
private def commuteName := "SLICE.COMMUTE-OR-PROOFP"
private def eqRefl := Formula.pequal (.var "X") (.var "X")

private def rejectEquation : Formula :=
  .pequal (.call rejectName (.cons (.var "X")
    (.cons (.var "AXIOMS") (.cons (.var "THMS") (.cons (.var "ATBL") .nil))))) (.quote .nil)

private def fixture : Profile where
  codec := Wire.stagedSyntax
  arities := ([("LOGIC.APPEALP", 1), ("LOGIC.CONCLUSION", 1), ("LOGIC.PROVABLEP", 4),
    (rejectName, 4), (commuteName, 4), ("LEVEL2.PROOFP", 4)] ++ prefixContext.arities :
      ArityTable).toObject
  axioms := [eqRefl.toObject, rejectEquation.toObject]
  candidates := [(rejectName, fun _ _ => false), (commuteName, commuteOrChecker)]

private def prove (method : String) (result : Formula) (premises : List Object := []) : Object :=
  .application method [result.toObject, .list premises]

private def fidelityLabel := "INSTALL-NEW-PROOFP-LEVEL2.PROOFP"
private def claim := fidelity rejectName

/-- A Level 1 appeal built from the frozen equation for the constant NIL function. -/
private def fidelityVerify : Event :=
  match claim with
  | .por _ (.por b c) =>
    let premise := prove "AXIOM" rejectEquation
    let left := prove "EXPANSION" (.por c b) [premise]
    let right := prove "PROPOSITIONAL-SCHEMA" (.por (.pnot c) c)
    let middle := prove "CUT" (.por b c) [left, right]
    .verify fidelityLabel claim.toObject (prove "EXPANSION" claim [middle])
  | _ => .verify fidelityLabel .nil .nil

private def authorized : State := ⟨baseline, [claim.toObject]⟩
private def successor : State := ⟨rejectName, [claim.toObject]⟩
private def switch : Event := .switch rejectName

example : State.initial.step fixture fidelityVerify = some authorized := by decide
example : authorized.step fixture switch = some successor := by decide
example : State.initial.run fixture [fidelityVerify, switch] = some successor := by decide

private theorem fixture_axioms : fixture.ValidObjects fixture.axioms := by
  intro raw member
  change raw ∈ [eqRefl.toObject, rejectEquation.toObject] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨eqRefl, by decide, fun _ => rfl⟩
  · refine ⟨rejectEquation, by decide, ?_⟩
    intro env
    let x := env "X"
    let axioms := env "AXIOMS"
    let thms := env "THMS"
    let atbl := env "ATBL"
    change Object.ofBool (fixture.checkObject rejectName x axioms thms atbl) = .nil
    unfold Profile.checkObject
    split
    · rfl
    · rfl

example : successor.Invariant fixture :=
  run_invariant fixture_axioms (initial_invariant _) (events := [fidelityVerify, switch]) (by decide)

private def ordinaryVerify : Event := .verify "REFLEXIVITY" eqRefl.toObject (prove "AXIOM" eqRefl)
example : (authorized.step fixture ordinaryVerify).isSome = true := by decide
example : (successor.step fixture ordinaryVerify).isNone = true := by decide

-- Source-shaped omissions, substitutions and false evidence.
example : (State.initial.run fixture [switch]).isNone = true := by decide
example : (State.initial.step { fixture with axioms := claim.toObject :: fixture.axioms }
    switch).isNone = true := by decide
example :
    (State.initial.run fixture
      [.verify fidelityLabel eqRefl.toObject (prove "AXIOM" eqRefl), switch]).isNone = true := by decide
example :
    (State.initial.step fixture
      (.verify fidelityLabel claim.toObject (prove "AXIOM" eqRefl))).isNone = true := by decide
example :
    (State.initial.step fixture
      (.verify fidelityLabel claim.toObject (prove "THEOREM" claim))).isNone = true := by decide
example : (authorized.step fixture (.switch "LEVEL2.PROOFP")).isNone = true := by decide
private def wrongArity : Profile :=
  { fixture with arities := ArityTable.toObject [(rejectName, 3)] }

example : (authorized.step wrongArity switch).isNone = true := by decide
example : (authorized.step fixture (.switch commuteName)).isNone = true := by decide
example : (authorized.step { fixture with candidates := [] } switch).isNone = true := by decide
example :
    ({ authorized with theorems := [(fidelity "QUOTE").toObject] } : State).step fixture
      (.switch "QUOTE") = none := by decide

private def alteredVerify : Event :=
  let altered := Formula.por eqRefl claim
  match fidelityVerify with
  | .verify label _ proof => .verify label altered.toObject (prove "EXPANSION" altered [proof])
  | _ => fidelityVerify

example :
    State.initial.step fixture alteredVerify = some ⟨baseline, [(Formula.por eqRefl claim).toObject]⟩ := by decide
example : (State.initial.run fixture [alteredVerify, switch]).isNone = true := by decide

-- Exact formula from the reconstructed tail, independently read as an object.
#guard match Wire.readObject "(POR* (PEQUAL* (LOGIC.APPEALP X) (QUOTE NIL))
  (POR* (PEQUAL* (LEVEL2.PROOFP X AXIOMS THMS ATBL) (QUOTE NIL))
    (PNOT* (PEQUAL* (LOGIC.PROVABLEP (LOGIC.CONCLUSION X) AXIOMS THMS ATBL) (QUOTE NIL)))))" with
  | .ok raw => raw == (fidelity "LEVEL2.PROOFP").toObject
  | .error _ => false

#guard match Wire.readStagedPrefix 1 "((SWITCH LEVEL2.PROOFP))" with
  | .ok [.switch "LEVEL2.PROOFP"] => true
  | _ => false

#guard ["(SWITCH)", "(SWITCH 3)", "(SWITCH . LEVEL2.PROOFP)", "(SWITCH LEVEL2.PROOFP NIL)",
  "(DEFINE LEVEL2.PROOFP (X AXIOMS THMS ATBL) (QUOTE NIL) NIL NIL)",
  "(SKOLEM WITNESS X NIL X)", "(FINISH PREDECESSOR)", "(EVAL X)",
  "(VERIFY LABEL (PEQUAL* X X) \"Proofs/level2/example.proof\")"].all
  (fun text => match Wire.readObject text >>= Wire.decodeStagedEvent with
    | .error _ => true
    | .ok _ => false)

-- Exact #5772 control proof, embedded in its inline VERIFY shape.
private def readControl (proof : String) : Except String Event := do
  let raw ← Wire.readObject
    s!"(VERIFY COMMUTE-OR-CONTROL (POR* (PEQUAL* X X) (PEQUAL* Y Y)) {proof})"
  Wire.decodeStagedEvent raw

private def controlProof := "(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y))
  ((EXPANSION (POR* (PEQUAL* Y Y) (PEQUAL* X X)) ((AXIOM (PEQUAL* X X))))))"

-- A direct comparison of checker verdicts, with no claimed SWITCH to this candidate.
private def acceptsWith (name : String) (proof : String) : Bool :=
  match readControl proof with
  | .ok (.verify _ statement raw) =>
    statement == raw.cdr.car && fixture.checkObject name raw (.list fixture.axioms) .nil fixture.arities
  | _ => false

#guard !acceptsWith baseline controlProof && acceptsWith commuteName controlProof
#guard [
  "(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y)))",
  "(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y)) ((AXIOM (PEQUAL* X X))))",
  "(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y))
    ((EXPANSION (POR* (PEQUAL* X X) (PEQUAL* Y Y)) ((AXIOM (PEQUAL* X X)))))",
  "(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y))
    ((EXPANSION (POR* (PEQUAL* Y Y) (PEQUAL* X X)) ((AXIOM (PEQUAL* X X))))) EXTRA)",
  "(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y))
    ((EXPANSION (POR* (PEQUAL* Y Y) (PEQUAL* X X)) ((THEOREM (PEQUAL* X X))))))"
  ].all (fun proof => !acceptsWith commuteName proof)

#print axioms baseline_valid
#print axioms appeal_reflection
#print axioms conclusion_reflection
#print axioms checker_reflection
#print axioms provable_reflection
#print axioms fidelity_sound
#print axioms initial_invariant
#print axioms switch_authorized
#print axioms step_invariant
#print axioms run_invariant
#print axioms commuteOrChecker_derivable
#print axioms fixture_axioms
#print axioms Wire.stagedSyntax
