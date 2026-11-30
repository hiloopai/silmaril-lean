module

import Silmaril.Logic.Milawa.FifthSwitch.Thms
import Silmaril.ProofFormats.Milawa.FifthSwitch.Defs
meta import Silmaril.ProofFormats.Milawa.FifthSwitch.Defs

open Silmaril.Milawa

private def fixture (header appeal : String) : Except String Unit := do
  let some [.symbol name, .symbol expected, atbl] := (← Wire.readObject header).properList |
    throw "invalid source differential fixture"
  let ctx : Context := { arities := ← Wire.decodeArities atbl, axioms := [] }
  let expected := expected == "T"
  match Wire.readLevel6RecipeDag appeal false "NIL" with
  | .error reason => if expected then throw s!"{name}: decode rejected: {reason}" else pure ()
  | .ok (_, proof) =>
    let [root] := proof.dag.roots | throw "expected a fixture root"
    let some node := proof.dag.nodes[root]? | throw "missing fixture root"
    let some payload := proof.extras[root]?.bind (·.native) | throw "missing native fixture extras"
    let .unsupported method := node.method | throw "expected a native method"
    let some inputs := node.premises.mapM fun i => (proof.dag.nodes[i]?).map Level2.DagNode.conclusion |
      throw "missing fixture premise"
    if payload.guard (Admission.arity ctx) method node.conclusion inputs != expected then
      throw s!"{name}: guard differs from source"

private def destructive : Except String Unit := do
  let literal := Level5.ClauseUpdate.literal Level4.trueTerm
  let known : Context := { arities := [], axioms := [], theorems := [literal] }
  let proof := "(CLAUSE.SIMPLE-LIMSPLIT-BLDR (PNOT* (PEQUAL* (QUOTE T) (QUOTE NIL))) " ++
    "((THEOREM (PNOT* (PEQUAL* (QUOTE T) (QUOTE NIL))))) (((QUOTE T)) 0))"
  let claim := "(PNOT* (PEQUAL* (QUOTE T) (QUOTE NIL)))"
  let recipe := s!"((SILMARIL.PREMISE {claim} NIL 0))"
  let (_, valid) ← Wire.readLevel6RecipeDag proof false recipe
  if Level6.check known valid != some [literal] then throw "valid scoped input rejected"
  if (Level6.check { known with theorems := [] } valid).isSome then throw "unproved theorem input accepted"
  for (label, recipe) in [
    ("missing recipe", "NIL"),
    ("extra root", s!"((SILMARIL.PREMISE {claim} NIL 0) (THEOREM {claim}))"),
    ("out-of-range input", s!"((SILMARIL.PREMISE {claim} NIL 1))"),
    ("altered input conclusion", "((SILMARIL.PREMISE (PEQUAL* A A) NIL 0))"),
    ("input with subproof", s!"((SILMARIL.PREMISE {claim} ((THEOREM {claim})) 0))"),
    ("false primitive", s!"((AXIOM {claim}))"),
    ("non-predecessor recipe", s!"((CLAUSE.SIMPLE-LIMSPLIT-BLDR {claim}))")] do
    match Wire.readLevel6RecipeDag proof false recipe with
    | .error _ => pure ()
    | .ok (_, parsed) =>
      if (Level6.check known parsed).isSome then throw s!"accepted {label}"
  let forward := { valid with recipes := [
    { dag := ⟨#[⟨.expansion, literal, [0], none⟩], [0]⟩, extras := #[{}] }] }
  if (Level6.check known forward).isSome then throw "accepted a forward recipe edge"

private def factorRecipe : Except String Unit := do
  let equation := Formula.pequal (.var "X") (.var "X")
  let goal := Formula.por (.pequal (.var "A") Level4.nilTerm) equation
  let ctx : Context := { arities := [], axioms := [equation] }
  let claim := "(POR* (PEQUAL* A (QUOTE NIL)) (PEQUAL* X X))"
  let proof := s!"(CLAUSE.FACTOR-BLDR {claim} NIL (X ((A . T))))"
  let recipe := s!"((EXPANSION {claim} ((AXIOM (PEQUAL* X X)))))"
  let (_, valid) ← Wire.readLevel6RecipeDag proof false recipe
  if Level6.check ctx valid != some [goal] then throw "valid factor expansion rejected"
  let compact := s!"((EXPANSION {claim} ((BUILD.REFLEXIVITY (PEQUAL* X X)))))"
  let (_, compactProof) ← Wire.readLevel6RecipeDag proof false compact
  if Level6.check ctx compactProof != some [goal] then throw "valid predecessor factor recipe rejected"
  if (Level6.check { ctx with axioms := [] } valid).isSome then throw "unproved factor axiom accepted"
  let forged := s!"((EXPANSION {claim} ((AXIOM (PEQUAL* X Y)))))"
  let (_, altered) ← Wire.readLevel6RecipeDag proof false forged
  if (Level6.check { ctx with axioms := [.pequal (.var "X") (.var "Y")] } altered).isSome then
    throw "factor recipe accepted a different proved premise"

#print axioms FifthSwitch.graph_derivable
#print axioms FifthSwitch.restricted_verify_derivable
#print axioms FifthSwitch.restricted_define_derivable

public def main (args : List String) : IO UInt32 := do
  let [source] := args | throw (IO.userError "expected source fixture path")
  let lines ← IO.FS.lines source
  if lines.isEmpty || lines.size % 2 != 0 then throw (IO.userError "invalid source fixture count")
  for i in [:lines.size / 2] do
    IO.ofExcept (fixture lines[i * 2]! lines[i * 2 + 1]!)
  IO.ofExcept destructive
  IO.ofExcept factorRecipe
  IO.println s!"{lines.size / 2} source guard differentials and 10 destructive recipe cases passed"
  return 0
