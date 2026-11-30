module

import Silmaril.Logic.Milawa.FifthSwitch.Thms
import Silmaril.ProofFormats.Milawa.FifthSwitch.Defs
meta import Silmaril.ProofFormats.Milawa.FifthSwitch.Defs

open Silmaril.Milawa

private def readList (line : String) : Except String (List Object) := do
  let some values := (← Wire.readObject line).properList | throw "expected a proper fixture list"
  return values

private def gates (values : List (String × Formula)) : List Object :=
  values.map fun (name, formula) => .list [.symbol name, formula.toObject]

private def excludedMethod (id : String) : Option String :=
  match id with
  | "UNSUPPORTED-LIMSPLIT" => some "unimplemented Level 6 method CLAUSE.SIMPLE-LIMSPLIT-BLDR"
  | "UNSUPPORTED-FACTOR" => some "unimplemented Level 6 method CLAUSE.FACTOR-BLDR"
  | "INHERITED-CUTOFF" => some "unimplemented Level 4 method CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE"
  | _ => none

private def compareCase (record text : String) : Except String Bool := do
  let [.symbol id, .symbol head, .symbol tree, .symbol excluded, arities, axioms, thms] ←
      readList record | throw "invalid source fixture"
  let ctx : Context := {
    arities := ← Wire.decodeArities arities
    axioms := ← Wire.decodeFormulas axioms
    theorems := ← Wire.decodeFormulas thms
    baseEval := true }
  let expected := (head == "T", tree == "T")
  match Wire.readLevel6Dag text with
  | .error reason =>
    if excluded == "T" && excludedMethod id == some reason then return true
    if expected == (false, false) then return false
    throw s!"{id}: unexpected codec refusal {reason}"
  | .ok (_, proof) =>
    let [index] := proof.dag.roots | throw "expected one fixture root"
    let some node := proof.dag.nodes[index]? | throw "missing root"
    if (excludedMethod id).isSome then throw s!"{id}: unsupported method decoded"
    let accepted := FifthSwitch.wrapperGate ctx && Level6.check ctx proof == some [node.conclusion]
    if excluded == "T" then
      if accepted || (Level6.lower ctx proof).isSome then
        throw s!"{id}: unsupported splitter arm accepted"
      return true
    let some inputs := node.premises.mapM (fun i => (proof.dag.nodes[i]?).map Level2.DagNode.conclusion) |
      throw "missing fixture premise"
    let head := match proof.extras[index]? with
      | some { clause := some clause, .. } =>
        Level6.simpleSplitGuard (Admission.arity ctx) clause node.conclusion inputs
      | _ => (Level6.lower ctx proof).isSome
    if (head, accepted) != expected then
      throw s!"{id}: Lean verdict {(head, accepted)} differs from source {expected}"
    return false

private def fixtures : List String → Except String (Nat × Nat)
  | [] => pure (0, 0)
  | record :: proof :: rest => do
    let excluded ← compareCase record proof
    let (count, other) ← fixtures rest
    return (count + 1, other + if excluded then 1 else 0)
  | _ => throw "missing fixture proof"

private def checkPins (raw : Array String) : Except String Unit := do
  let pins ← Wire.readLevel6DefinitionPins raw
  let args := SecondSwitch.formals
  let definitions := (Level6.fallback, Admission.DefinitionKey.function args FourthSwitch.stepBody) :: pins
  let ctx : Context := {
    arities := SecondSwitch.primitiveArities ++ FifthSwitch.requiredArities ++ [(Level6.fallback, 4)]
    axioms := Level4.axiomGates.map Prod.snd
    theorems := FourthSwitch.level6Fidelity :: FifthSwitch.theoremGates.map Prod.snd }
  let history : Admission.State := ⟨ctx, definitions⟩
  let install := fun state =>
    ({ state := ⟨state⟩ } : FifthSwitch.Predecessor).install FifthSwitch.switchCommand pins
  let reason := fun (result : Except String FifthSwitch.Restricted) =>
    match result with | .error text => text | .ok _ => ""
  if !FifthSwitch.hasPinnedBodies pins history || !FifthSwitch.wrapperGate ctx then
    throw "source pins or gate mismatch"
  if reason (install history) != "the exact Level 6 fidelity formula has not been verified by Level 5" then
    throw "formula membership substituted for checked fidelity"
  let wrong : FirstSwitch.RawCommand :=
    ⟨.application "SWITCH" [.symbol FourthSwitch.candidate], none, none⟩
  let prior : FifthSwitch.Predecessor := ⟨⟨history⟩, none⟩
  if reason (prior.install wrong pins) != "expected the exact Level 6 SWITCH record" then
    throw "changed switch command was accepted"
  for (name, _) in FifthSwitch.requiredArities ++ [(Level6.fallback, 4)] do
    let some (.function formals body) := definitions.lookup name | throw "missing bound definition"
    let replacement : Admission.DefinitionKey := .function formals (.cons body .nil)
    let state := { history with definitions := (name, replacement) :: definitions }
    if reason (install state) != "Level 6 checker definitions differ" then
      throw s!"changed definition {name} was accepted"
  let changed := { history with context := { ctx with arities := (FifthSwitch.candidate, 3) :: ctx.arities } }
  if reason (install changed) != "Level 6 checker definitions differ" then
    throw "changed candidate arity was accepted"
  let empty := Level3.Proof.ofDag ⟨#[], []⟩
  for raw in ([⟨FourthSwitch.level6FidelityHeader, some "Proofs/other.proof", none⟩,
      ⟨ThirdSwitch.level5FidelityHeader, some FourthSwitch.level6FidelityPath, none⟩] :
      List FirstSwitch.RawCommand) do
    match FifthSwitch.verifyFidelity prior.state raw empty with
    | .error "expected the exact Level 6 fidelity VERIFY" => pure ()
    | _ => throw "altered fidelity header or path was accepted"

private def unsupportedGraphControls : Except String Unit := do
  for method in Level6.dispatcher.drop 1 do
    let node : Level2.DagNode := ⟨.unsupported method, Wire.simpleSplitControlFormula, [], none⟩
    let proof : Level6.Proof := { dag := ⟨#[node], [0]⟩, extras := #[{ prior := .none, clause := some [Level4.trueTerm] }] }
    if (Level6.lower prefixContext proof).isSome then throw s!"unsupported method lowered: {method}"

public def main (args : List String) : IO Unit := do
  let [fixturePath, pinsPath] := args | throw (IO.userError "expected fixtures and exact Level 6 pins")
  let dispatch :: fallback :: axioms :: thms :: cases := (← IO.FS.lines fixturePath).toList |
    throw (IO.userError "missing dispatcher and wrapper fixtures")
  let result ← IO.ofExcept do
    let expected := Level6.dispatcher.map fun name =>
      Object.list [.symbol name, .application (name ++ "-OKP") [.symbol "X", .symbol "ATBL"]]
    if (← readList dispatch) != expected then throw "source dispatcher differs"
    if (← Wire.readObject fallback) !=
        .list [.symbol "T", .application Level6.fallback (SecondSwitch.formals.map Object.symbol)] then
      throw "source fallback differs"
    if (← readList axioms) != gates Level4.axiomGates || (← readList thms) != gates FifthSwitch.theoremGates then
      throw "source wrapper gate formulas differ"
    unsupportedGraphControls
    fixtures cases
  IO.ofExcept (checkPins (← IO.FS.lines pinsPath))
  IO.println s!"{Level6.dispatcher.length} source methods, exact Level 5 fallback, {FifthSwitch.requiredArities.length} DEFINE pins"
  IO.println s!"{result.1 - result.2} differential cases, {result.2} source-positive excluded fixtures"

#print axioms FifthSwitch.graph_derivable
#print axioms FifthSwitch.install_authorized
#print axioms FifthSwitch.fidelity_derivable
#print axioms FifthSwitch.restricted_verify_derivable
