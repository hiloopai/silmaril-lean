module

import Silmaril.Logic.Milawa.ThirdSwitch.Thms
import Silmaril.Logic.Milawa.Level3.Thms
import Silmaril.ProofFormats.Milawa.ThirdSwitch.Defs
meta import Silmaril.ProofFormats.Milawa.ThirdSwitch.Defs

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
  Level4.dispatcher.map fun (name, args) =>
    .list [.symbol name, .application (name ++ "-OKP") (args.map Object.symbol)]

private def compareCase (record proof : String) : Except String Nat := do
  let [.symbol id, .symbol head, .symbol tree, .symbol excluded, arities, axioms, thms] ←
      readList record | throw "invalid source fixture"
  let ctx : Context := {
    arities := ← Wire.decodeArities arities
    axioms := ← Wire.decodeFormulas axioms
    theorems := ← Wire.decodeFormulas thms
    baseEval := true }
  let expected := (head == "T", tree == "T")
  match Wire.readLevel4Dag proof false with
  | .error reason =>
    if excluded == "T" then
      if reason.startsWith "unimplemented Level 4 method " then return 1
      throw s!"{id}: wrong unsupported-method rejection {reason}"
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
        if let some disjoined := Level4.Rewrite.variant name then
          match payload with
          | .rewrite trace => Level4.Rewrite.guard ctx disjoined trace node.conclusion inputs
          | _ => false
        else if Level4.inDispatcher name then
          Level4.guard (Admission.arity ctx) name node.conclusion inputs node.extras
        else if Level3.hasMethod name then
          Level3.guard (Admission.arity ctx) name node.conclusion inputs node.extras payload
        else Level2.checkRule ctx node.method node.conclusion inputs node.extras
      | _ => Level2.checkRule ctx node.method node.conclusion inputs node.extras
    let checked := Level4.wrapperGate ctx && Level4.check ctx proof == some [node.conclusion]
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

private def unsupported : List String :=
  ["CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE"]

#guard (Level4.dispatcher.map Prod.fst |>.filter (fun name => !Level4.hasMethod name)) ==
  unsupported

private def checkPins (lines : Array String) : Except String Unit := do
  let selected ← lines.toList.filterM fun line => do
    if line.startsWith "(DEFINE " then
      let (header, _) ← Wire.readStandaloneCommand line
      pure ((ThirdSwitch.requiredArities.lookup header.cdr.car.symbolName).isSome)
    else pure false
  let pins ← Wire.readLevel4DefinitionPins selected.toArray
  let ctx : Context := {
    arities := SecondSwitch.primitiveArities ++ ThirdSwitch.requiredArities
    axioms := Level4.axiomGates.map Prod.snd
    theorems := Staged.fidelity ThirdSwitch.candidate :: Level4.theoremGates.map Prod.snd }
  let history : Admission.State := ⟨ctx, pins⟩
  let prior : ThirdSwitch.Predecessor := { state := ⟨history⟩ }
  let rejection := fun (value : Except String ThirdSwitch.Restricted) => match value with
    | .ok _ => ""
    | .error reason => reason
  if !ThirdSwitch.hasPinnedBodies pins history || !Level4.wrapperGate ctx then
    throw "source pin or wrapper test failed"
  if rejection (prior.install ThirdSwitch.switchCommand pins) !=
      "the exact Level 4 fidelity formula has not been verified by Level 3" then
    throw "theorem membership without checked admission must be rejected"
  for name in [ThirdSwitch.stepChecker, "CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR-OKP"] do
    let changed : ThirdSwitch.Predecessor :=
      { state := ⟨{ history with definitions := (name, .reserved) :: pins }⟩ }
    if rejection (changed.install ThirdSwitch.switchCommand pins) != "Level 4 checker definitions differ" then
      throw s!"changed definition {name} was not rejected"
  let changed : ThirdSwitch.Predecessor :=
    { state := ⟨{ history with context := { ctx with arities := (ThirdSwitch.candidate, 3) :: ctx.arities } }⟩ }
  if rejection (changed.install ThirdSwitch.switchCommand pins) != "Level 4 checker definitions differ" then
    throw "changed wrapper arity was not rejected"
  let state : ThirdSwitch.Restricted := ⟨history⟩
  let empty := Level3.Proof.ofDag ⟨#[], []⟩
  for raw in ([⟨ThirdSwitch.level5FidelityHeader, some "Proofs/other.proof", none⟩,
      ⟨ThirdSwitch.fidelityHeader, some ThirdSwitch.level5FidelityPath, none⟩] :
      List FirstSwitch.RawCommand) do
    match state.verifyLevel5Fidelity raw empty with
    | .error "expected the exact Level 5 fidelity VERIFY" => pure ()
    | _ => throw "altered Level 5 fidelity header or path was not rejected at the boundary"

public def main (args : List String) : IO Unit := do
  let [fixturePath, indexPath] := args | throw (IO.userError "expected fixtures and Level 4 index")
  let dispatch :: fallback :: axioms :: thms :: cases := (← IO.FS.lines fixturePath).toList |
    throw (IO.userError "missing dispatcher or wrapper fixtures")
  let verified ← IO.ofExcept do
    if (← readList dispatch) != orderedDispatcher then throw "source dispatcher differs"
    if (← Wire.readObject fallback) !=
        .list [.symbol "T", .application "LEVEL3.STEP-OKP" (SecondSwitch.formals.map Object.symbol)] then
      throw "source fallback differs"
    if (← readList axioms) != gates Level4.axiomGates ||
        (← readList thms) != gates Level4.theoremGates then
      throw "source wrapper gate formulas differ"
    for name in unsupported do
      let text := s!"({name} (PEQUAL* X X))"
      match Wire.readLevel4Dag text false with
      | .error reason =>
        if reason != s!"unimplemented Level 4 method {name}" then throw reason
      | .ok _ => throw s!"unsupported method decoded {name}"
      let (_, dag) ← Wire.readDagWith (fun tag => .ok (.unsupported tag)) text false
      if (Level4.check prefixContext (Level3.Proof.ofDag dag)).isSome then
        throw s!"unsupported method passed graph checking {name}"
    fixtures cases
  IO.ofExcept (checkPins (← IO.FS.lines indexPath))
  IO.println s!"{Level4.dispatcher.length} exact dispatcher entries, {ThirdSwitch.requiredArities.length} DEFINE pins, 35 wrapper formulas"
  IO.println s!"{verified.1 - verified.2} source differential cases, {verified.2} source-positive unsupported control"
  IO.println "unsupported cutoff codec and graph refusal"

#print axioms ThirdSwitch.graph_derivable
#print axioms ThirdSwitch.install_authorized
#print axioms ThirdSwitch.fidelity_derivable
#print axioms ThirdSwitch.restricted_verify_derivable
#print axioms ThirdSwitch.verifyFidelity_refines
#print axioms ThirdSwitch.restricted_verify_refines

#print axioms ThirdSwitch.restricted_define_derivable
#print axioms ThirdSwitch.restricted_define_refines
#print axioms ThirdSwitch.level5_fidelity_derivable
#print axioms ThirdSwitch.level5_fidelity_refines
