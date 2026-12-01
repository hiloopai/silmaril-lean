module

import Silmaril.Logic.Milawa.SixthSwitch.Thms
import Silmaril.ProofFormats.Milawa.SixthSwitch.Defs
meta import Silmaril.ProofFormats.Milawa.SixthSwitch.Defs

open Silmaril.Milawa

private def arity (name : String) (count : Nat) : Bool :=
  ([ ("NOT", 1), ("IF", 3), ("IFF", 2), ("EQUAL", 2), ("F", 1), ("G", 2) ].lookup name) == some count

private def fixture (text : String) : Except String Unit := do
  let some [.symbol name, lift, .nat liftLimit, .nat splitLimit, clause, children, claim, supported] :=
    (← Wire.readObject text).properList | throw "invalid source fixture"
  let some clause := clause.properList | throw s!"{name}: improper clause fixture"
  let some children := children.properList | throw s!"{name}: improper residual fixture"
  let payload : Level7.Split := ⟨lift != .nil, liftLimit, splitLimit, ← clause.mapM Wire.decodeTerm⟩
  let inputs ← children.mapM Wire.decodeFormula
  let result ← Wire.decodeFormula claim
  if payload.sourceGuard arity result inputs != (supported != .nil) then
    throw s!"{name}: ordered residuals disagree with the source"
  if payload.sourceGuard arity result (result :: inputs) then throw s!"{name}: additional residual accepted"
  if inputs != inputs.reverse && payload.sourceGuard arity result inputs.reverse then
    throw s!"{name}: reordered residuals accepted"
  if payload.sourceGuard arity (.pnot result) inputs then throw s!"{name}: changed conclusion accepted"
  if { payload with clause := [] }.sourceGuard arity result inputs then throw s!"{name}: empty clause accepted"

private def recipeMutations : Except String Unit := do
  let term := Term.var "P"
  let claim := Level5.ClauseUpdate.literal term
  let ctx : Context := { arities := [], axioms := [claim] }
  let premise : Level2.DagNode := ⟨.axiom, claim, [], none⟩
  let node : Level2.DagNode := ⟨.unsupported Level7.split, claim, [0], none⟩
  let marker : Level2.DagNode := ⟨.unsupported Level6.Native.inputMethod, claim, [], none⟩
  let recipe : Level7.SplitRecipe := ⟨⟨#[marker], [0]⟩, #[{ input := some 0 }]⟩
  let payload : Level7.Split := ⟨false, 10, 0, [term]⟩
  let proof : Level7.Proof := ⟨⟨⟨#[premise, node], [1]⟩, #[⟨.none, none, none⟩, ⟨.none, none, none⟩], []⟩,
    #[none, some payload], some [recipe]⟩
  if Level7.check ctx proof != some [claim] then throw "checked premise marker rejected"
  if (Level7.check { ctx with axioms := [] } proof).isSome then
    throw "recipe marker escaped the original context"
  let badSlot := { recipe with extras := #[{ input := some 1 }] }
  let badFormula := { recipe with dag := ⟨#[{ marker with conclusion := .pnot claim }], [0]⟩ }
  let forwardEdge : Level7.SplitRecipe :=
    ⟨⟨#[⟨.contraction, claim, [1], none⟩, marker], [0]⟩, #[{}, { input := some 0 }]⟩
  let invalid := { premise with conclusion := .pnot claim }
  let skippedLeaf : Level7.SplitRecipe := ⟨⟨#[marker, invalid], [0]⟩, recipe.extras.push {}⟩
  for candidates in [[], [recipe, recipe], [badSlot], [badFormula], [forwardEdge], [skippedLeaf]] do
    if (Level7.check ctx { proof with splitRecipes := some candidates }).isSome then
      throw "malformed or unchecked split recipe accepted"

#print axioms SixthSwitch.graph_derivable
#print axioms SixthSwitch.restricted_verify_derivable
#print axioms SixthSwitch.restricted_define_derivable

public def main (args : List String) : IO UInt32 := do
  let [fixtures] := args | throw (IO.userError "expected source fixtures")
  let lines ← IO.FS.lines fixtures
  if lines.size != 16 then throw (IO.userError "unexpected source fixture count")
  for line in lines do
    IO.ofExcept (fixture line)
  for malformed in ["(CLAUSE.SPLIT-BLDR (PEQUAL* P P) NIL (NIL BAD 0 (P)))",
      "(CLAUSE.SPLIT-BLDR (PEQUAL* P P) NIL (NIL 0 0 (P . Q)))"] do
    if (Wire.readLevel7Dag malformed).isOk then throw (IO.userError "malformed split payload accepted")
  IO.ofExcept recipeMutations
  IO.println s!"{lines.size} source frontier differentials and destructive controls passed"
  return 0
