module

import Silmaril.Logic.Milawa.Level7.Blocks.Thms
import Silmaril.Logic.Milawa.SixthSwitch.Thms
meta import Silmaril.Logic.Milawa.Level7.Blocks.Defs

open Silmaril.Milawa

#print axioms Level7.Blocks.checked
#print axioms SixthSwitch.restricted_verify_derivable
#print axioms SixthSwitch.restricted_define_derivable

private def testBlocks : IO Unit := do
  let p := Term.var "P"
  let claim := Level5.ClauseUpdate.literal p
  let other := Level5.ClauseUpdate.literal (.var "Q")
  let ctx : Context := { arities := [], axioms := [claim, other] }
  let premise : Level2.DagNode := ⟨.axiom, claim, [], none⟩
  let different : Level2.DagNode := { premise with conclusion := other }
  let split : Level2.DagNode := ⟨.unsupported Level7.split, claim, [0], none⟩
  let marker : Level2.DagNode := ⟨.unsupported Level6.Native.inputMethod, claim, [], none⟩
  let recipe : Level7.SplitRecipe := ⟨⟨#[marker], [0]⟩, #[{ input := some 0 }]⟩
  let source (candidate : Level7.SplitRecipe) : Level7.Blocks.Recipes :=
    ⟨1, fun i => if i == 0 then some candidate else none⟩
  let proof : Level7.Proof := ⟨⟨⟨#[premise, different, split], [1, 2, 0, 2]⟩,
      Array.replicate 3 { prior := .none }, []⟩,
    #[none, none, some ⟨false, 10, 0, [p]⟩], none⟩
  let checked := some [other, claim, claim, claim]
  for size in [1, 2, 3, 128] do
    unless Level7.Blocks.check ctx proof (source recipe) size == checked do
      throw (IO.userError s!"exact ordered roots rejected for block size {size}")
  let changeNodes := fun nodes => { proof with inherited := { proof.inherited with
    dag := { proof.inherited.dag with nodes } } }
  let foreign := { premise with method := .theorem }
  let forged := { premise with method := Level7.Blocks.boundaryMethod }
  let badNodes := [("early self reference", #[premise, different, { split with premises := [2] }]),
    ("foreign index", #[premise, different, { split with premises := [3] }]),
    ("altered earlier formula", #[premise, different, { split with premises := [1] }]),
    ("unadmitted theorem", #[premise, foreign, split]), ("forged original marker", #[premise, forged, split])]
  for (name, nodes) in badNodes do
    if (Level7.Blocks.check ctx (changeNodes nodes) (source recipe) 2).isSome then
      throw (IO.userError s!"accepted {name}")
  let forgedRecipe : Level7.SplitRecipe := ⟨⟨#[marker, forged], [0]⟩, recipe.extras.push {}⟩
  let alteredRecipe := { recipe with dag := { recipe.dag with nodes := #[{ marker with conclusion := other }] } }
  let wrongSlot := { recipe with extras := #[{ input := some 1 }] }
  -- This theorem is outside the root, with the same formula available as a premise slot.
  let invalidLeaf : Level7.SplitRecipe := ⟨⟨#[marker, foreign], [0]⟩, recipe.extras.push {}⟩
  for (name, candidate) in [("forged recipe marker", forgedRecipe), ("altered marker formula", alteredRecipe),
      ("foreign recipe slot", wrongSlot), ("unadmitted off-root theorem", invalidLeaf)] do
    if (Level7.Blocks.check ctx proof (source candidate) 2).isSome then
      throw (IO.userError s!"accepted {name}")
  if (Level7.Blocks.check { ctx with axioms := [other] } proof (source recipe) 2).isSome ||
      (Level7.Blocks.check ctx proof ⟨0, fun _ => none⟩ 2).isSome ||
      (Level7.Blocks.check ctx proof ⟨2, fun _ => some recipe⟩ 2).isSome then
    throw (IO.userError "foreign context or incorrect recipe count accepted")

public def main : IO UInt32 := do
  testBlocks
  IO.println "Level 7 block roots and destructive boundary tests passed"
  return 0
