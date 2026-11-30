module

import Silmaril.Logic.Milawa.SecondSwitch.Thms
import Silmaril.Logic.Milawa.Admission.Thms
import Silmaril.Logic.Milawa.Level3.Thms
import Silmaril.ProofFormats.Milawa.SecondSwitch.Defs
meta import Silmaril.ProofFormats.Milawa.SecondSwitch.Defs

open Silmaril.Milawa

private def objects (raw : Object) : Except String (List Object) :=
  match raw.properList with
  | some values => .ok values
  | none => .error "expected a proper fixture list"

private def readList (line : String) : Except String (List Object) :=
  Wire.readObject line >>= objects

private def gates (values : List (String × Formula)) : List Object :=
  values.map fun (name, formula) => .list [.symbol name, formula.toObject]

private def orderedDispatcher : List Object :=
  Level3.dispatcher.map fun name =>
    let args := if name == "BUILD.MODUS-PONENS-LIST" || name == "BUILD.DISJOINED-MODUS-PONENS-LIST"
      then [.symbol "X"] else [.symbol "X", .symbol "ATBL"]
    .list [.symbol name, .application (name ++ "-OKP") args]

private def compareCase (record proof : String) : Except String Nat := do
  let [.symbol id, .symbol head, .symbol tree, .symbol excluded, arities, axioms, thms] ←
      readList record | throw "invalid source fixture"
  let ctx : Context := {
    arities := ← Wire.decodeArities arities
    axioms := ← Wire.decodeFormulas axioms
    theorems := ← Wire.decodeFormulas thms
    baseEval := true }
  let expected := (head == "T", tree == "T")
  match Wire.readLevel3Dag proof false with
  | .error _ =>
    if excluded == "T" then
      let (_, typed) ← Wire.readDagWith (fun name => .ok (.unsupported name)) proof false
      if (Level3.check ctx (Level3.Proof.ofDag typed)).isSome then throw s!"{id}: unsupported method passed graph checking"
      return 1
    if expected == (false, false) then return 0
    throw s!"{id}: typed decoder rejected a valid source case"
  | .ok (_, proof) =>
    let dag := proof.dag
    if excluded == "T" then throw s!"{id}: an unimplemented method reached graph checking"
    let [root] := dag.roots | throw "expected one fixture root"
    let some node := dag.nodes[root]? | throw "missing fixture root"
    let some inputs := node.premises.mapM (fun i => (dag.nodes[i]?).map Level2.DagNode.conclusion)
      | throw "missing fixture child"
    let some payload := proof.extras[root]? | throw "missing fixture auxiliary data"
    let guard := match node.method with
      | .unsupported name =>
        if Level3.hasMethod name then
          Level3.guard (Admission.arity ctx) name node.conclusion inputs node.extras payload
        else Level2.checkRule ctx node.method node.conclusion inputs node.extras
      | _ => Level2.checkRule ctx node.method node.conclusion inputs node.extras
    let checked := SecondSwitch.wrapperGate ctx && Level3.check ctx proof == some [node.conclusion]
    if (guard, checked) != expected then
      throw s!"{id}: Lean verdict {(guard, checked)} differs from source {expected}"
    pure 0

private def fixtures : List String → Except String (Nat × Nat)
  | [] => .ok (0, 0)
  | metadata :: proof :: rest => do
    let excluded ← compareCase metadata proof
    let (count, other) ← fixtures rest
    return (count + 1, excluded + other)
  | _ => .error "incomplete source fixture"

private def pinControls : Bool :=
  let ctx : Context := {
    arities := SecondSwitch.primitiveArities ++ SecondSwitch.definitionPins.map
      (fun pin => (pin.name, pin.formals.length))
    axioms := SecondSwitch.axiomGates.map Prod.snd
    theorems := Staged.fidelity SecondSwitch.candidate :: SecondSwitch.theoremGates.map Prod.snd }
  let defs := SecondSwitch.definitionPins.map (fun pin =>
    (pin.name, Admission.DefinitionKey.function pin.formals pin.body))
  let state : FirstSwitch.State := { history := ⟨ctx, defs⟩, active := .level2 }
  let prior : SecondSwitch.Predecessor := { state }
  let badWrapper := (SecondSwitch.candidate, Admission.DefinitionKey.function SecondSwitch.formals .nil)
  let wrongBody : SecondSwitch.Predecessor :=
    { state := { state with history := { state.history with definitions := badWrapper :: defs } } }
  let badArities := (SecondSwitch.candidate, 3) :: ctx.arities
  let wrongArity : SecondSwitch.Predecessor :=
    { state := { state with history := { state.history with context := { ctx with arities := badArities } } } }
  let rejected := fun (result : Except String SecondSwitch.Restricted) =>
    match result with
    | .error reason => reason
    | .ok _ => ""
  SecondSwitch.hasPinnedBodies state.history && SecondSwitch.wrapperGate ctx &&
    rejected (prior.install SecondSwitch.switchCommand) ==
      "the exact Level 3 fidelity formula has not been verified by Level 2" &&
    rejected (wrongBody.install SecondSwitch.switchCommand) == "Level 3 checker definitions differ" &&
    rejected (wrongArity.install SecondSwitch.switchCommand) == "Level 3 checker definitions differ" &&
    rejected (prior.install { SecondSwitch.switchCommand with path := some "elsewhere" }) ==
      "expected the exact Level 3 SWITCH record"

#guard pinControls

private def rejectsForgedRecipe : Bool :=
  let ctx : Context := { arities := [], axioms := [] }
  let claim := Level3.reflexivityAxiom
  let schema : Level3.Schema :=
    ⟨"FORGED", .hole "CLAIM", [], [], [], [], [⟨.hole "CLAIM", .step "BUILD.AXIOM" []⟩]⟩
  match Level3.Schema.lower {} (Admission.arity ctx) 1 schema claim [] none #[] with
  | some (root, nodes) => ((⟨nodes, [root]⟩ : Level2.Dag).check ctx).isNone
  | none => false

#guard rejectsForgedRecipe

public def main (args : List String) : IO Unit := do
  let [fixturePath, indexPath] := args | throw (IO.userError "expected fixture and Level 3 index")
  let dispatch :: fallback :: axioms :: thms :: cases := (← IO.FS.lines fixturePath).toList |
    throw (IO.userError "missing dispatcher or wrapper fixtures")
  let verified ← IO.ofExcept do
    if Level3.dispatcher.length != 56 || !Level3.dispatcher.all Level3.hasMethod then
      throw "the native inventory does not cover the dispatcher"
    if (← readList dispatch) != orderedDispatcher then throw "source dispatcher differs"
    if (← Wire.readObject fallback) !=
        .list [.symbol "T", .application "LEVEL2.STEP-OKP" (SecondSwitch.formals.map Object.symbol)] then
      throw "source fallback differs"
    if (← readList axioms) != gates SecondSwitch.axiomGates ||
        (← readList thms) != gates SecondSwitch.theoremGates then
      throw "source wrapper gate formulas differ"
    fixtures cases
  let index := (← IO.FS.lines indexPath).filter (fun line => !line.trimAscii.isEmpty)
  for pin in SecondSwitch.definitionPins do
    let some line := index[pin.index - 4613]? | throw (IO.userError "missing pinned DEFINE")
    let (header, path) ← IO.ofExcept (Wire.readStandaloneCommand line)
    IO.ofExcept (Wire.checkLevel3DefinitionRecord pin.index header path)
  IO.println s!"{Level3.dispatcher.length} exact branches and fallback, ten DEFINE pins, 24 wrapper formulas"
  IO.println s!"{verified.1 - verified.2} source differential cases, {verified.2} unsupported controls"

#print axioms Level3.derivable
#print axioms SecondSwitch.install_authorized
#print axioms SecondSwitch.fidelity_derivable
#print axioms SecondSwitch.restricted_verify_derivable
#print axioms Admission.Event.verify_of_derivable
#print axioms Admission.DefineEvent.admitWith_derivable
#print axioms SecondSwitch.verifyFidelity_refines
#print axioms SecondSwitch.restricted_verify_refines
#print axioms SecondSwitch.restricted_define_derivable
#print axioms SecondSwitch.restricted_define_refines
