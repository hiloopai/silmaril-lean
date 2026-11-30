module

import Silmaril.Logic.Milawa.FirstSwitch.Thms
import Silmaril.Logic.Milawa.Admission.Thms
import Silmaril.ProofFormats.Milawa.FirstSwitch.Defs
meta import Silmaril.ProofFormats.Milawa.FirstSwitch.Defs

open Silmaril.Milawa Silmaril.Milawa.FirstSwitch

private def rawDefine (name : String) (args : List String) (rawBody : Object)
    (path : String := "Proofs/local.proofs") : RawCommand :=
  ⟨.application "DEFINE" [.symbol name, .list (args.map Object.symbol), rawBody, .nil, .symbol "T"],
    some path, some .nil⟩

private def nilBody : Object := (Term.quote .nil).toObject

private def fixtureSeed : Admission.State :=
  ⟨{ prefixContext with baseEval := true, induction := true }, []⟩

private def declarations : List RawCommand :=
  [rawDefine flagChecker ("FLAG" :: formals) nilBody,
   rawDefine "LOGIC.APPEALP" ["X"] nilBody,
   rawDefine "LOGIC.CONCLUSION" ["X"] (.symbol "X"),
   rawDefine "LOGIC.PROVABLEP" formals nilBody]

private def candidateDefine : RawCommand := rawDefine candidate formals body.toObject definitionPath

private def switchCommand : RawCommand := ⟨.application "SWITCH" [.symbol candidate], none, none⟩

private def claim := Staged.fidelity candidate

private def prove (tag : String) (f : Formula) (premises : List Object := []) : Object :=
  .application tag [f.toObject, .list premises]

private def rawVerify (label : String) (f : Formula) (proof : Object) : RawCommand :=
  ⟨.application "VERIFY" [.symbol label, f.toObject], some "Proofs/local.proof", some proof⟩

/-- This authored context defines APPEALP to return NIL. Its admitted equation
supplies the first fidelity disjunct in the local predecessor proof. -/
private def verifyFidelity (label : String) : RawCommand :=
  match claim with
  | .por a b =>
    let axiomProof := prove "AXIOM" a
    let expanded := prove "EXPANSION" (.por b a) [axiomProof]
    let schema := prove "PROPOSITIONAL-SCHEMA" (.por (.pnot b) b)
    rawVerify label claim (prove "CUT" claim [expanded, schema])
  | _ => rawVerify label claim .nil

private def exactControl : Except String RawCommand := do
  let (header, path) ← Wire.readStandaloneCommand
    "(VERIFY COMMUTE-OR-CONTROL (POR* (PEQUAL* X X) (PEQUAL* Y Y)) \"Proofs/commute-or-control.proof\")"
  let proof ← Wire.readObject
    "(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y)) ((EXPANSION (POR* (PEQUAL* Y Y) (PEQUAL* X X)) ((AXIOM (PEQUAL* X X))))))"
  return ⟨header, path, some proof⟩

private def before (definition : RawCommand := candidateDefine) : Except String State :=
  (declarations ++ [definition]).foldlM Wire.firstSwitchStep (State.initial fixtureSeed)

private def refused (result : Except String State) : Bool :=
  match result with
  | .error _ => true
  | .ok _ => false

private def rejection (result : Except String State) : Option String :=
  match result with
  | .error reason => some reason
  | .ok _ => none

private def localControls : Except String Bool := do
  let predecessor ← before
  let control ← exactControl
  let verified ← Wire.firstSwitchStep predecessor (verifyFidelity "ARBITRARY-LABEL")
  let successor ← Wire.firstSwitchStep verified switchCommand
  let final ← Wire.firstSwitchStep successor control
  let graphControl ← Wire.level2DagStep successor control.header "Proofs/commute-or-control.proof"
    "(BUILD.COMMUTE-OR (POR* (PEQUAL* X X) (PEQUAL* Y Y)) ((EXPANSION (POR* (PEQUAL* Y Y) (PEQUAL* X X)) ((AXIOM (PEQUAL* X X))))))"
  let graphMismatch := Wire.level2DagStep successor control.header "Proofs/local.proof"
    "(AXIOM (PEQUAL* X X))"
  return
    predecessor.candidateRecord.isSome && predecessor.fidelityRecord.isNone &&
    rejection (Wire.firstSwitchStep predecessor switchCommand) ==
      some "the exact fidelity formula has not been verified by the predecessor" &&
    rejection (Wire.firstSwitchStep verified control) == some "VERIFY proof rejected" &&
    successor.active == .level2 && successor.history.context.induction &&
    successor.history.context.arities == verified.history.context.arities &&
    successor.history.context.axioms == verified.history.context.axioms &&
    successor.history.context.theorems == verified.history.context.theorems &&
    successor.history.definitions == verified.history.definitions &&
    final.history.context.theorems.length == successor.history.context.theorems.length + 1 &&
    graphControl.history.context.theorems == final.history.context.theorems &&
    rejection graphMismatch == some "VERIFY raw conclusion differs from the statement" &&
    refused (Wire.firstSwitchStep successor switchCommand)

#guard localControls == .ok true

private def localNegatives : Except String Bool := do
  let predecessor ← before
  let fidelity := verifyFidelity "INSTALL-NEW-PROOFP-LEVEL2.PROOFP"
  let reflexivity := Formula.pequal (.var "X") (.var "X")
  let ordinary := rawVerify "INSTALL-NEW-PROOFP-LEVEL2.PROOFP" reflexivity (prove "AXIOM" reflexivity)
  let labelOnly ← Wire.firstSwitchStep predecessor ordinary
  let altered ← before (rawDefine candidate formals nilBody definitionPath)
  let alternateHint := Object.application "DEFINE"
    [.symbol candidate, .list (formals.map Object.symbol), body.toObject, .nil, .nil]
  let unpinned ← before { candidateDefine with header := alternateHint }
  return unpinned.candidateRecord.isNone && altered.candidateRecord.isNone &&
    refused (Wire.firstSwitchStep altered switchCommand) &&
    refused (Wire.firstSwitchStep labelOnly switchCommand) &&
    refused (Wire.firstSwitchStep predecessor { fidelity with proof := ordinary.proof }) &&
    refused (Wire.firstSwitchStep predecessor (rawVerify "UNAVAILABLE" claim (prove "THEOREM" claim))) &&
    refused (Wire.firstSwitchStep predecessor
      { switchCommand with header := .application "SWITCH" [.symbol candidate, .nil] }) &&
    refused (Wire.firstSwitchStep predecessor
      { switchCommand with header := .application "SWITCH" [.symbol "LEVEL3.PROOFP"] })

#guard localNegatives == .ok true

#print axioms FirstSwitch.active_derivable
#print axioms FirstSwitch.switch_authorized
#print axioms FirstSwitch.wrapper_value
#print axioms FirstSwitch.flag_proof_body_value
#print axioms FirstSwitch.flag_list_body_value
#print axioms FirstSwitch.realized_wrapper
#print axioms FirstSwitch.candidate_agreement_of_flag
#print axioms FirstSwitch.fidelity_valid

/-- A recursive declaration whose second ordered obligation uses a Level 2
method. This authored context supplies the two premises as assumptions. -/
private def level2TerminationControls : Except String Bool := do
  let body ← Wire.readObject "(IF (CONSP X) (TEST.RECUR (CDR X)) (QUOTE NIL))"
  let measure ← Wire.readObject "(RANK X)"
  let args := Object.list [.symbol "X"]
  let event ← Wire.decodeDefine "TEST.RECUR" args body measure .nil
  let [ordinal, .por progress ruler] := event.obligations
    | throw "expected ordinal and progress obligations"
  let initial : Admission.State := ⟨{ fixtureSeed.context with
    axioms := ordinal :: (.por ruler progress) :: fixtureSeed.context.axioms }, []⟩
  let pred := State.initial initial
  let succ := { pred with active := .level2 }
  let header := Object.application "DEFINE"
    [.symbol event.name, args, body, measure, .nil]
  let ordinalProof := prove "AXIOM" ordinal
  let stepProof := prove "BUILD.COMMUTE-OR" (.por progress ruler)
    [prove "AXIOM" (.por ruler progress)]
  let raw : RawCommand := ⟨header, some "Proofs/local.proofs", some (.list [ordinalProof, stepProof])⟩
  let admitted ← Wire.firstSwitchStep succ raw
  let dag : Level2.Dag := ⟨#[
    ⟨.axiom, ordinal, [], none⟩,
    ⟨.axiom, .por ruler progress, [], none⟩,
    ⟨.commuteOr, .por progress ruler, [1], none⟩], [0, 2]⟩
  let graphAdmitted ← succ.admitDagDefine event dag
  let graphRepeated ← graphAdmitted.admitDagDefine event dag
  let outOfOrder := { raw with proof := some (.list [stepProof, ordinalProof]) }
  let unproved := { raw with proof := some (.list [ordinalProof, prove "AXIOM" (.por progress ruler)]) }
  return admitted.history.context.arities.lookup event.name == some 1 &&
    admitted.history.context.axioms.head? == some event.equation &&
    admitted.history.context.theorems == pred.history.context.theorems &&
    graphAdmitted.history.context.arities == admitted.history.context.arities &&
    graphAdmitted.history.context.axioms == admitted.history.context.axioms &&
    graphAdmitted.history.definitions == admitted.history.definitions &&
    graphRepeated.history.context == graphAdmitted.history.context &&
    graphRepeated.history.definitions == graphAdmitted.history.definitions &&
    rejection (succ.admitDagDefine event { dag with roots := [2, 0] }) ==
      some "wrong ordered termination conclusions" &&
    rejection (succ.admitDagDefine event { dag with roots := [0] }) ==
      some "wrong ordered termination conclusions" &&
    refused (pred.admitDagDefine event dag) &&
    refused (Wire.firstSwitchStep pred raw) &&
    rejection (Wire.firstSwitchStep succ outOfOrder) == some "wrong ordered termination conclusions" &&
    rejection (Wire.firstSwitchStep succ unproved) == some "termination proof rejected"

#guard level2TerminationControls == .ok true

#print axioms FirstSwitch.level2_verify_derivable
#print axioms FirstSwitch.level2_define_derivable
#print axioms FirstSwitch.dag_verify_derivable
#print axioms FirstSwitch.dag_define_derivable
#print axioms Admission.DefineEvent.admitWith_witness
#print axioms FirstSwitch.dag_verify_refines
#print axioms FirstSwitch.dag_define_refines
#print axioms FirstSwitch.switch_hasModel
