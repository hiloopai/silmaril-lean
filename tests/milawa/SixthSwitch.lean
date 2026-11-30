module

import Silmaril.Logic.Milawa.SixthSwitch.Thms
import Silmaril.ProofFormats.Milawa.SixthSwitch.Defs
meta import Silmaril.ProofFormats.Milawa.SixthSwitch.Defs

open Silmaril.Milawa

private def context (arities : ArityTable) : Context :=
  { arities, axioms := Level4.axiomGates.map Prod.snd,
    theorems := FifthSwitch.theoremGates.map Prod.snd, baseEval := true }

private def fixture (header text : String) : Except String Unit := do
  let some [.symbol name, .symbol source, .symbol supported, atbl] := (← Wire.readObject header).properList |
    throw "invalid differential fixture"
  let ctx := context (← Wire.decodeArities atbl)
  let expected := source == "T" && supported == "T"
  match Wire.readLevel7Dag text with
  | .error reason => if expected then throw s!"{name}: {reason}" else pure ()
  | .ok (_, proof) =>
    let [root] := proof.inherited.dag.roots | throw "expected a single source fixture"
    let some node := proof.inherited.dag.nodes[root]? | throw "missing fixture root"
    let some payload := proof.splits[root]?.join | throw "missing fixture split extras"
    let some premises := node.premises.mapM
        (fun i => (proof.inherited.dag.nodes[i]?).map Level2.DagNode.conclusion) |
      throw "missing fixture premise"
    if payload.guard (Admission.arity ctx) node.conclusion premises != expected ||
        (Level7.check ctx proof).isSome != expected then
      throw s!"{name}: restricted checker differs from the source differential"

private def pinsAndMutations (pins : List (String × Admission.DefinitionKey)) : Except String Unit := do
  let history : Admission.State := ⟨context (SixthSwitch.requiredArities ++ SecondSwitch.primitiveArities), pins⟩
  if !SixthSwitch.hasPinnedBodies pins history then throw "pinned exact source bodies do not match"
  for (name, _) in pins do
    let mutated := pins.map fun pair => if pair.1 == name then (name, .reserved) else pair
    if SixthSwitch.hasPinnedBodies pins { history with definitions := mutated } then
      throw s!"changed definition {name} accepted"
  let arity := { history.context with arities := (SixthSwitch.candidate, 3) :: history.context.arities }
  if SixthSwitch.hasPinnedBodies pins { history with context := arity } then
    throw "changed wrapper arity accepted"
  let fallbackName := Level7.fallback
  let fallback := pins.map fun pair => if pair.1 == fallbackName then
    (fallbackName, .function SecondSwitch.formals (.symbol "T")) else pair
  if SixthSwitch.hasPinnedBodies fallback { history with definitions := fallback } then
    throw "changed fallback accepted even with matching alternate pins"
  let projected := { history with context := { history.context with
    theorems := SixthSwitch.fidelityFormula :: history.context.theorems } }
  let withoutReceipt : SixthSwitch.Predecessor := ⟨⟨projected⟩, none⟩
  match withoutReceipt.install SixthSwitch.switchCommand pins with
  | .error reason =>
    if reason != "the exact Level 7 fidelity formula has not been verified by Level 6" then throw reason
  | .ok _ => throw "ordinary theorem membership was accepted in place of fidelity admission"
  let mutatedSwitch : FirstSwitch.RawCommand :=
    { SixthSwitch.switchCommand with header := .application "SWITCH" [.symbol "LEVEL6.PROOFP"] }
  if (withoutReceipt.install mutatedSwitch pins).isOk then throw "changed SWITCH accepted"
  let empty : Level6.Proof := { dag := ⟨#[], []⟩, extras := #[] }
  let raw : FirstSwitch.RawCommand := ⟨SixthSwitch.fidelityHeader, some SixthSwitch.fidelityPath, none⟩
  for changed in [{ raw with header := Wire.splitControlHeader }, { raw with path := some "Proofs/other" }] do
    match SixthSwitch.checkFidelity ⟨history⟩ changed empty with
    | .error reason =>
      if reason != "expected the exact Level 7 fidelity VERIFY" then throw reason
    | .ok _ => throw "changed fidelity command accepted"

private def graphMutations (controlText : String) : Except String Unit := do
  let (appeal, proof) ← Wire.readLevel7Dag controlText
  if appeal != Wire.splitControlAppeal then throw "unexpected control appeal"
  let ctx := context SecondSwitch.primitiveArities
  if Level7.check ctx proof != some [Wire.splitControlFormula] then throw "control rejected"
  if (Level6.check ctx proof.inherited).isSome then throw "Level 6 accepted the Level 7 control"
  let withoutNativePayload := { proof with splits := #[none] }
  if (Level7.check ctx withoutNativePayload).isSome then throw "missing split payload accepted"
  let noFacts := { ctx with axioms := [], theorems := [], baseEval := false }
  if (Level7.check noFacts proof).isSome then throw "split guard accepted without a baseline witness"
  let some lower7 := Level7.lower ctx proof | throw "missing native recipe"
  let some lower6 := Level6.lower ctx lower7 | throw "missing Level 6 recipe"
  let some lower5 := Level5.lower ctx lower6 | throw "missing Level 5 recipe"
  let some lower4 := Level4.lower ctx lower5 | throw "missing Level 4 recipe"
  let some graph := Level3.lower ctx lower4 | throw "missing baseline graph"
  if graph.check ctx != some [Wire.splitControlFormula] then throw "control graph lacks a baseline witness"

#print axioms SixthSwitch.graph_derivable
#print axioms SixthSwitch.checked_fidelity_derivable
#print axioms SixthSwitch.fidelity_derivable
#print axioms SixthSwitch.install_authorized
#print axioms SixthSwitch.restricted_verify_derivable

public def main (args : List String) : IO UInt32 := do
  let [source, staged] := args | throw (IO.userError "expected source fixtures and staged pins")
  let fixtures ← IO.FS.lines source
  if fixtures.isEmpty || fixtures.size % 2 != 0 then throw (IO.userError "invalid fixture count")
  for i in [:fixtures.size / 2] do
    IO.ofExcept (fixture fixtures[i * 2]! fixtures[i * 2 + 1]!)
  let root := System.FilePath.mk staged
  let pins ← IO.ofExcept (Wire.readLevel7DefinitionPins (← IO.FS.lines (root / "level7-definitions.events")))
  IO.ofExcept (pinsAndMutations pins)
  IO.ofExcept (graphMutations (← IO.FS.readFile (root / Wire.splitControlPath)))
  IO.println s!"{fixtures.size / 2} source differential cases, {pins.length} exact DEFINE pins and destructive controls passed"
  return 0
