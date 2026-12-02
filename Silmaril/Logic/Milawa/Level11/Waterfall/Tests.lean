module

import Silmaril.Logic.Milawa.Level11.Waterfall.Thms
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms
meta import Silmaril.Logic.Milawa.Level11.Waterfall.Defs

namespace Silmaril.Milawa.Level11.Waterfall.Tests

open Level1 (Appeal)

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def d : Term := .var "D"
private def neg (t : Term) : Term := unary "NOT" t
private def f (t : Term) : Term := unary "F" t
private def conditional : Clause := [f (.call "IF" (.ofList [a, b, c]))]
private def closed : Clause := [a, neg a]
private def boundedRows : Goals := [[neg a, f b], [a, f c]]
private def old : Goals := [conditional, closed, [d], [d]]
private def current : Goals := boundedRows ++ [[d], [d]]

private def tuple (xs : List Object) : Object := xs.foldr .cons .nil
private def bounded : Split.Options := ⟨true, 1, 1⟩
private def live : World := { index := 4, liftlimit := 1, splitlimit := 1 }
private def shadow : World := { index := 4 }
private def worlds : List World := [live, shadow]
private def strategy : Object :=
  .cons (.nat 12) (.cons (.symbol "SPLIT") (.symbol "ARBITRARY-FINAL-ATOM"))

private def stops (goals : Goals) : Forest :=
  goals.foldr (fun clause rest => .cons (stop clause) rest) .nil

private def splitNode : Waterstep :=
  .node "SPLIT" conditional (splitExtras bounded) (stops boundedRows)
private def closeNode : Waterstep := .node "SPLIT" closed (splitExtras bounded) .nil
private def record : Forest := .cons splitNode (.cons closeNode (stops [[d], [d]]))
private def extras : Extras := ⟨record, "MISSING-THEORY", strategy, 1, 4, true, false⟩

private def left : Formula := .por (literal (neg a)) (literal (f b))
private def right : Formula := .por (literal a) (literal (f c))

private def ctx : Context where
  arities := [("IF", 3), ("EQUAL", 2), ("IFF", 2), ("NOT", 1), ("F", 1)]
  axioms := Level9.Wrapper.Source.axiomGates ++ [literal d]
  theorems := Level9.Wrapper.Source.theoremGates ++ [left, right, literal d]

private def ax (claim : Formula) : Appeal := .node .axiom claim [] .none
private def thm (claim : Formula) : Appeal := .node .theorem claim [] .none
private def pool : GoalVector ctx current :=
  ⟨[thm left, thm right, thm (literal d), ax (literal d)], by decide +kernel, by decide +kernel⟩
private theorem ready : Level9.Wrapper.SourceContext ctx :=
  (Level9.Wrapper.checkContext_iff ctx).mp (by decide +kernel)

#guard recompute ctx worlds extras old == some record
#guard record.roots == old
#guard record.frontier == current
#guard sourceOk ctx worlds "WATERFALL" extras old current
#guard !(sourceOk ctx worlds "CLEANUP" extras old current)
#guard !(sourceOk ctx worlds "WATERFALL" extras old current.reverse)
#guard !(sourceOk ctx worlds "WATERFALL" extras old (boundedRows ++ [[d]]))
#guard !(sourceOk ctx worlds.reverse "WATERFALL" extras old current)
#guard !(sourceOk ctx [{ live with noexec := ["NIL"] }, live] "WATERFALL" extras old current)
#guard !(sourceOk ctx (worlds ++ [{ shadow with noexec := ["NIL"] }]) "WATERFALL" extras old current)
#guard !(sourceOk ctx worlds "WATERFALL" { extras with worldIndex := 5 } old current)
#guard !(sourceOk ctx worlds "WATERFALL" { extras with maxDepth := 0, records := stops old } old old)
#guard !(record.arityOk { ctx with arities := [("NOT", 1)] })
#guard !(sourceOk ctx worlds "WATERFALL" { extras with records := .cons closeNode (.cons splitNode
  (stops [[d], [d]])) } old current)

-- The depth check occurs before looking at the current technique. A reached
-- conditional rewrite remains gated, while a stable UREWRITE advances.
private def control := extras.control ctx worlds live

private def splitThenRewrite : Object := tuple [.symbol "SPLIT", .symbol "UREWRITE"]
#guard run control splitThenRewrite 1 splitThenRewrite conditional == some splitNode
#guard run control splitThenRewrite 1 splitThenRewrite [d] == some (stop [d])
#guard run control splitThenRewrite 2 splitThenRewrite conditional == some splitNode
#guard (run control splitThenRewrite 1 (tuple [.symbol "CREWRITE"]) closed).isNone
#guard (run control splitThenRewrite 1 (tuple [.symbol "CREWRITE-ONCE"]) closed).isNone
#guard run control .nil 0 (tuple [.symbol "CREWRITE"]) closed == some (stop closed)

private def claimedRewrite : Forest :=
  .cons (.node "UREWRITE" conditional (tuple [.symbol "MISSING-THEORY", .truth, .nil])
    (stops [[d]])) .nil
#guard claimedRewrite.shapeOk
#guard claimedRewrite.roots == [conditional]
#guard claimedRewrite.frontier == [[d]]
#guard !(sourceOk ctx worlds "WATERFALL"
  { extras with records := claimedRewrite, strategy := tuple [.symbol "UREWRITE"] }
  [conditional] [[d]])

-- A bounded split restarts at the head of the strategy on each child.
private def nested : Clause := [f (.call "IF" (.ofList [a, .call "IF" (.ofList [b, c, d]), d]))]
#guard (run control strategy 2 strategy nested).any (fun
  | .node "SPLIT" _ _ (.cons (.node "SPLIT" _ _ _) _) => true
  | _ => false)

private theorem duplicateRoute {proofs : List Appeal}
    (routed : ForestRouting ctx worlds 4 pool.proofs record proofs) :
    proofs.drop 2 = [thm (literal d), thm (literal d)] := by
  cases routed with
  | cons _ rows =>
    cases rows with
    | cons _ rows =>
      cases rows with
      | cons first rows =>
        cases rows with
        | cons second rows =>
          cases rows
          obtain ⟨p, pEq, firstEq⟩ := first.stop_lookup rfl
          obtain ⟨q, qEq, secondEq⟩ := second.stop_lookup rfl
          have firstClaim : p = literal d := (Option.some.inj pEq).symm
          have secondClaim : q = literal d := (Option.some.inj qEq).symm
          subst p q
          have firstAppeal : pool.proofs.find? (fun r => r.claim == literal d) =
              some (thm (literal d)) := rfl
          rw [firstAppeal] at firstEq secondEq
          cases firstEq
          cases secondEq
          rfl

example : ∃ output : GoalVector ctx old, ForestRouting ctx worlds 4 pool.proofs record output.proofs ∧
    output.proofs.drop 2 = [thm (literal d), thm (literal d)] := by
  obtain ⟨output, routed⟩ := backward_witness (worlds := worlds) (method := "WATERFALL")
    (extras := extras) (old := old) (by decide +kernel) (by decide +kernel) ready pool
  exact ⟨output, routed, duplicateRoute routed⟩

private def decodeTerm : Object → Option Term
  | .cons (.symbol "NOT") (.cons (.symbol name) (.symbol "NIL")) => some (neg (.var name))
  | .symbol name => if variableName name then some (.var name) else none
  | _ => none

private def rawClosed : Object := tuple [.symbol "A", tuple [.symbol "NOT", .symbol "A"]]
private def noLift : Split.Options := ⟨false, 1, 1⟩
private def rawSplit : Object := .cons (.cons (.symbol "SPLIT") rawClosed) (.cons (splitExtras noLift) .nil)
private def rawExtras (forest fast : Object) : Object :=
  tuple [forest, .symbol "LIVE", tuple [.symbol "NOLIFT-SPLIT"], .nat 1, .nat 4, fast, .nil]

#guard rawSourceOk decodeTerm ctx worlds "WATERFALL" (rawExtras (tuple [rawSplit]) .truth) [closed] []
#guard (decodeForest decodeTerm (.cons rawSplit (.nat 9))).any Forest.shapeOk
#guard !(rawSourceOk decodeTerm ctx worlds "WATERFALL" (rawExtras (.cons rawSplit (.nat 9)) .truth)
  [closed] [])
#guard !(rawSourceOk decodeTerm ctx worlds "WATERFALL" (rawExtras (tuple [rawSplit]) (.nat 1))
  [closed] [])
#guard (Extras.decode decodeTerm (tuple [tuple [rawSplit], .symbol "LIVE",
  tuple [.symbol "NOLIFT-SPLIT"], .nat 1, .nat 4, .truth])).isNone
#guard (decodeStep decodeTerm (.cons (.cons (.symbol "STOP") .nil) (.cons .nil .nil))).isNone
#guard (decodeStep decodeTerm (.cons (.cons (.symbol "STOP") (.cons (.symbol "A") (.nat 8)))
  (.cons .nil .nil))).isNone
#guard (Waterstep.node "STOP" [a] .truth .nil).shapeOk
#guard !(Waterstep.node "STOP" [a] .truth .nil).transitionOk ctx worlds 4

-- Total ACL2 accessors read NIL extras and NIL substeps through an
-- atomic cdr. Exact production equality still rejects the short record.
private def rawShort : Object := .cons (.cons (.symbol "STOP") (tuple [.symbol "D"])) (.nat 8)
#guard (decodeStep decodeTerm rawShort).any (fun step => step.shapeOk && step.transitionOk ctx worlds 4)
#guard !(rawSourceOk decodeTerm ctx worlds "WATERFALL"
  (rawExtras (tuple [rawSplit, rawShort]) .truth) [closed, [d]] [[d]])

private def onlyClosed : Extras :=
  ⟨.cons (.node "SPLIT" closed (splitExtras noLift) .nil) .nil, "LIVE",
    tuple [.symbol "NOLIFT-SPLIT"], 1, 4, true, false⟩

example : ∃ output : GoalVector ctx [closed], ForestRouting ctx worlds 4 [] onlyClosed.records output.proofs :=
  backward_witness (worlds := worlds) (method := "WATERFALL") (extras := onlyClosed) (old := [closed])
    (by decide +kernel) (by decide +kernel) ready (⟨[], rfl, rfl⟩ : GoalVector ctx [])

#print axioms runForest_spec
#print axioms sourceOk_iff
#print axioms backward_witness
#print axioms StepRouting.stop_lookup

end Silmaril.Milawa.Level11.Waterfall.Tests
