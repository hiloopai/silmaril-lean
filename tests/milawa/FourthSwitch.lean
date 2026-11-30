module

import Silmaril.Logic.Milawa.FourthSwitch.Thms
import Silmaril.ProofFormats.Milawa.FourthSwitch.Defs
meta import Silmaril.ProofFormats.Milawa.FourthSwitch.Defs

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
  Level5.dispatcher.map fun (name, args) =>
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
  match Wire.readLevel5Dag proof false with
  | .error reason =>
    if excluded == "T" then
      if reason == "unimplemented Level 4 method CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE" then return 1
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
    let guard := match node.method with
      | .unsupported name =>
        match Level5.ClauseUpdate.variant name with
        | some kind => node.extras.isNone && Level5.ClauseUpdate.guard kind node.conclusion inputs
        | none =>
          if Level5.inDispatcher name then (Level5.lower ctx proof).isSome
          else Level4.guard (Admission.arity ctx) name node.conclusion inputs node.extras
      | _ => Level2.checkRule ctx node.method node.conclusion inputs node.extras
    let checked := FourthSwitch.wrapperGate ctx && Level5.check ctx proof == some [node.conclusion]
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

#guard Level5.dispatcher.all (fun (name, _) => Level5.hasMethod name)

private def checkPins (lines : Array String) : Except String Unit := do
  let selected ← lines.toList.filterM fun line => do
    if line.startsWith "(DEFINE " then
      let (header, _) ← Wire.readStandaloneCommand line
      pure ((FourthSwitch.requiredArities.lookup header.cdr.car.symbolName).isSome)
    else pure false
  let pins ← Wire.readLevel5DefinitionPins selected.toArray
  let ctx : Context := {
    arities := SecondSwitch.primitiveArities ++ FourthSwitch.requiredArities
    axioms := Level4.axiomGates.map Prod.snd
    theorems := ThirdSwitch.level5Fidelity :: FourthSwitch.theoremGates.map Prod.snd }
  let history : Admission.State := ⟨ctx, pins⟩
  let prior : FourthSwitch.Predecessor := { state := ⟨history⟩ }
  let rejection := fun (value : Except String FourthSwitch.Restricted) => match value with
    | .ok _ => ""
    | .error reason => reason
  if !FourthSwitch.hasPinnedBodies pins history || !FourthSwitch.wrapperGate ctx then
    throw "source pin or wrapper test failed"
  if rejection (prior.install FourthSwitch.switchCommand pins) !=
      "the exact Level 5 fidelity formula has not been verified by Level 4" then
    throw "theorem membership without checked admission must be rejected"
  for (name, _) in FourthSwitch.requiredArities do
    let changed : FourthSwitch.Predecessor :=
      { state := ⟨{ history with definitions := (name, .reserved) :: pins }⟩ }
    if rejection (changed.install FourthSwitch.switchCommand pins) != "Level 5 checker definitions differ" then
      throw s!"changed definition {name} was not rejected"
  let changed : FourthSwitch.Predecessor :=
    { state := ⟨{ history with context := { ctx with arities := (FourthSwitch.candidate, 3) :: ctx.arities } }⟩ }
  if rejection (changed.install FourthSwitch.switchCommand pins) != "Level 5 checker definitions differ" then
    throw "changed wrapper arity was not rejected"
  let state : ThirdSwitch.Restricted := ⟨history⟩
  let empty := Level3.Proof.ofDag ⟨#[], []⟩
  for raw in ([⟨ThirdSwitch.level5FidelityHeader, some "Proofs/other.proof", none⟩,
      ⟨ThirdSwitch.fidelityHeader, some ThirdSwitch.level5FidelityPath, none⟩] :
      List FirstSwitch.RawCommand) do
    match FourthSwitch.verifyFidelity state raw empty with
    | .error "expected the exact Level 5 fidelity VERIFY" => pure ()
    | _ => throw "altered Level 5 fidelity header or path was not rejected at the boundary"
  let successor : FourthSwitch.Restricted := ⟨history⟩
  for raw in ([⟨FourthSwitch.level6FidelityHeader, some "Proofs/other.proof", none⟩,
      ⟨ThirdSwitch.level5FidelityHeader, some FourthSwitch.level6FidelityPath, none⟩] :
      List FirstSwitch.RawCommand) do
    match successor.verifyLevel6Fidelity raw empty with
    | .error "expected the exact Level 6 fidelity VERIFY" => pure ()
    | _ => throw "altered Level 6 fidelity header or path was not rejected at the boundary"
  match Wire.level5DagStep successor 8557 (.application "SWITCH" [.symbol "LEVEL6.PROOFP"]) "" "" with
  | .error "expected a Level 6 predecessor record" => pure ()
  | _ => throw "the Level 5 predecessor driver crossed the fifth-switch boundary"

private def checkNullaryWitness : Except String Unit := do
  let term := Term.lambdaApp [] Level4.trueTerm .nil
  let exact := Formula.pequal term term
  let (_, input) ← Wire.readLevel5Dag
    "(BUILD.LAMBDA-PEQUAL-BY-ARGS (PEQUAL* ((LAMBDA NIL (QUOTE T))) ((LAMBDA NIL (QUOTE T)))) NIL (NIL (QUOTE T)))"
    false
  let ctx : Context := {
    arities := SecondSwitch.primitiveArities
    axioms := Level4.axiomGates.map Prod.snd
    theorems := FourthSwitch.theoremGates.map Prod.snd }
  let some first := Level5.lower ctx input | throw "missing native lowering"
  let some second := Level4.lower ctx first | throw "missing Level 4 lowering"
  let some baseline := Level3.lower ctx second | throw "missing baseline witness"
  let #[leaf, root] := baseline.nodes | throw "expected the two-step baseline witness"
  if leaf.method != .axiom || root.method != .instantiation || root.premises != [0] ||
      baseline.roots != [1] || baseline.check ctx != some [exact] then
    throw "unexpected baseline witness for the exact control"
  let changed := { baseline with nodes := #[{ leaf with conclusion := exact }, root] }
  if (changed.check ctx).isSome then throw "mutated baseline leaf accepted"
  let changed := { baseline with nodes := #[leaf, { root with premises := [1] }] }
  if (changed.check ctx).isSome then throw "forward reference accepted"

public def main (args : List String) : IO Unit := do
  let [fixturePath, indexPath] := args | throw (IO.userError "expected fixtures and Level 5 index")
  let dispatch :: fallback :: axioms :: thms :: cases := (← IO.FS.lines fixturePath).toList |
    throw (IO.userError "missing dispatcher or wrapper fixtures")
  let verified ← IO.ofExcept do
    if (← readList dispatch) != orderedDispatcher then throw "source dispatcher differs"
    if (← Wire.readObject fallback) !=
        .list [.symbol "T", .application "LEVEL4.STEP-OKP" (SecondSwitch.formals.map Object.symbol)] then
      throw "source fallback differs"
    if (← readList axioms) != gates Level4.axiomGates ||
        (← readList thms) != gates FourthSwitch.theoremGates then
      throw "source wrapper gate formulas differ"
    let cutoff := "(CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE (PEQUAL* X X))"
    let (_, dag) ← Wire.readDagWith (fun tag => .ok (.unsupported tag)) cutoff false
    if (Level5.check prefixContext (Level3.Proof.ofDag dag)).isSome then
      throw "the inherited cutoff passed graph checking"
    fixtures cases
  IO.ofExcept (checkPins (← IO.FS.lines indexPath))
  IO.ofExcept checkNullaryWitness
  IO.println s!"{Level5.dispatcher.length} exact dispatcher entries, {FourthSwitch.requiredArities.length} DEFINE pins, 46 wrapper formulas"
  IO.println s!"{verified.1 - verified.2} source differential cases, {verified.2} source-positive excluded fixture(s)"
  IO.println "all 25 Level 5 branches enabled and inherited cutoff fails closed"
  IO.println "exact nullary baseline witness checked, mutated leaf and forward reference rejected"

#print axioms FourthSwitch.graph_derivable
#print axioms FourthSwitch.install_authorized
#print axioms FourthSwitch.fidelity_derivable
#print axioms FourthSwitch.restricted_verify_derivable
#print axioms FourthSwitch.verifyFidelity_refines
#print axioms FourthSwitch.restricted_verify_refines
#print axioms FourthSwitch.restricted_define_derivable
#print axioms FourthSwitch.level6_fidelity_derivable
#print axioms FourthSwitch.restricted_define_refines
#print axioms FourthSwitch.level6_fidelity_refines
