module

import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Thms
import Silmaril.Logic.Milawa.Level10.Live.Fast.Thms
meta import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Defs

namespace Silmaril.Milawa.Level11.Rewrite.Conditional.TacticPlan.Tests

open ClauseRewrite.Live (StepRecord application failTrace forceTrace)

private def a : Term := .var "A"
private def x : Term := .var "X"
private def z : Term := .var "Z"
private def hyp : Hypothesis := ⟨x, .weak, false, 0⟩
private def rule : Rule := ⟨"COND", "OUTSIDE", [hyp, hyp], "IFF", unary "F" x, x, [], []⟩
private def world (r : Rule) : World :=
  { index := 4, forcingp := true, blimit := 1, depth := 2
    theories := [("LIVE", .node "F" .empty .empty [("OUTSIDE", [r])])] }
private def ctx : Context :=
  { arities := [("IF", 3), ("IFF", 2), ("EQUAL", 2), ("NOT", 1), ("F", 1), ("+", 2)]
    theorems := [rule.formula] }
private def target := unary "F" a
private def firstBox : Level8.Hypbox := ⟨[z, target], []⟩
private def lastBox : Level8.Hypbox := ⟨[], [z, a]⟩
private def forceAt (box : Level8.Hypbox) := (forceTrace box a).formula
private def row (box : Level8.Hypbox) : Level8.CcStep :=
  ⟨target, box, .rewrite (.conditionalRule (application box target true rule [("X", a)])
    [forceTrace box a, forceTrace box a])⟩
private def middleBox : Level8.Hypbox := ⟨[target], [a]⟩
private def reverseRecord : List Level8.CcStep :=
  [row lastBox, ⟨z, middleBox, .rewrite (failTrace middleBox z true)⟩, row firstBox]
private def fields : Level10.PlanFields := ⟨[target, z, target], [a, z, a],
  "LIVE", [forceAt lastBox, forceAt firstBox]⟩

#guard make ctx [world rule] 4 "LIVE" true fields.original == some (.live ⟨fields, none⟩)
#guard make ctx [world rule] 4 "LIVE" false fields.original ==
  some (.live ⟨fields, reverseRecord.mapM StepRecord.ofStep⟩)
#guard (reverseRecord.mapM StepRecord.ofStep).isSome
#guard !(make ctx [world rule] 4 "LIVE" false fields.original ==
  some (.live ⟨fields, reverseRecord.reverse.mapM StepRecord.ofStep⟩))

-- Comparing the stored reversed prime directly would misclassify FAIL.
#guard make ctx [world rule] 4 "LIVE" true [a, z] == some (.failed [a, z])
#guard make ctx [world rule] 4 "LIVE" false [a, z] == some (.failed [a, z])
#guard (make ctx [world rule] 4 "LIVE" false []).isNone
#guard (make ctx [world rule] 5 "LIVE" true [a, z]).isNone

private def closingBox : Level8.Hypbox := ⟨[trueTerm], []⟩
private def closingFields : Level10.PlanFields :=
  ⟨[target, trueTerm], [], "LIVE", [forceAt closingBox]⟩
#guard make ctx [world rule] 4 "LIVE" true closingFields.original == some (.live ⟨closingFields, none⟩)
#guard (make ctx [world rule] 4 "LIVE" false closingFields.original).any fun
  | .live p => p.fields == closingFields && p.record.any (fun steps => steps.length == 2)
  | .failed _ => false

private def capped : Rule := { rule with hyps := [{ hyp with limitp := true }, hyp] }
#guard (make ctx [world capped] 4 "LIVE" true fields.original).isNone
#guard (make ctx [world capped] 4 "LIVE" false fields.original).isNone
#guard (make ctx [world rule] 4 "LIVE" true [call2 "+" (.quote (.nat 1073741823)) (.quote (.nat 1))]).isNone

#print axioms project_spec
#print axioms make_spec
#print axioms failed_spec
#print axioms progressed_spec
#print axioms Level10.Live.Fast.summary_of_compute

end Silmaril.Milawa.Level11.Rewrite.Conditional.TacticPlan.Tests
