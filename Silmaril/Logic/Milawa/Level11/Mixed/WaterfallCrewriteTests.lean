module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level11.History.Thms
import Silmaril.Logic.Milawa.Level11.Waterfall.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.WaterfallCrewriteTests

open Waterfall (Forest Waterstep stop)
open Rewrite (forcedClause)
open ClauseRewrite.Live (StepRecord application failTrace forceTrace)

set_option maxRecDepth 4096

private def a : Term := .var "A"
private def x : Term := .var "X"
private def z : Term := .var "Z"
private def target := unary "F" a
private def hyp : Hypothesis := ⟨x, .weak, false, 0⟩
private def rule : Rule := ⟨"COND", "OUTSIDE", [hyp, hyp], "IFF", unary "F" x, x, [], []⟩
private def ruleTheory (r : Rule) : Theory := .node "F" .empty .empty [("OUTSIDE", [r])]
private def world : World :=
  { index := 4, forcingp := true, blimit := 1, depth := 2, liftlimit := 1, splitlimit := 1
    theories := [("LIVE", ruleTheory rule), ("LIVE", .empty)] }
private def shadow : World := { world with theories := [("LIVE", .empty)] }
private def worlds := [world, shadow]

private def forceAt (box : Level8.Hypbox) : Formula := (forceTrace box a).formula
private def rewriteAt (box : Level8.Hypbox) : Level8.CcStep :=
  ⟨target, box, .rewrite (.conditionalRule (application box target true rule [("X", a)])
    [forceTrace box a, forceTrace box a])⟩
private def early : Level8.Hypbox := ⟨[z, target], []⟩
private def late : Level8.Hypbox := ⟨[], [z, a]⟩
private def middle : Level8.Hypbox := ⟨[target], [a]⟩
private def closer : Level8.Hypbox := ⟨[trueTerm], []⟩
private def openRecord : List Level8.CcStep :=
  [rewriteAt late, ⟨z, middle, .rewrite (failTrace middle z true)⟩, rewriteAt early]
private def closedRecord : List Level8.CcStep :=
  [⟨trueTerm, ⟨[], [a]⟩, .rewrite (failTrace ⟨[], [a]⟩ trueTerm true)⟩, rewriteAt closer]

private def openFields : Level10.PlanFields :=
  ⟨[target, z, target], [a, z, a], "LIVE", [forceAt late, forceAt early]⟩
private def closedFields : Level10.PlanFields :=
  ⟨[target, trueTerm], [], "LIVE", [forceAt closer]⟩
private def openChildren : Goals := [openFields.prime, forcedClause (forceAt late), forcedClause (forceAt early)]
private def closedChildren : Goals := [forcedClause (forceAt closer)]
private def unchanged : Clause := [z, a]
private def old : Goals := [openFields.original, unchanged, closedFields.original]
private def current : Goals := openChildren ++ [unchanged] ++ closedChildren

private def claimOf (clause : Clause) : Formula := (clauseFormula clause).getD (literal nilTerm)
private def ctx : Context :=
  { arities := Envelope.Source.fixedArities ++ [("F", 1), ("G", 1), ("H", 1)]
    axioms := Envelope.Source.axiomGates ++ current.map claimOf
    theorems := Envelope.Source.theoremGates ++ [rule.formula] }

private def tuple (xs : List Object) : Object := xs.foldr .cons .nil
private def one (step : Waterstep) : Forest := .cons step .nil
private def stops (goals : Goals) : Forest := goals.foldr (fun row tail => .cons (stop row) tail) .nil
private def fastPlan (fields : Level10.PlanFields) : Level10.Live.Plan := ⟨fields, none⟩
private def slowPlan (fields : Level10.PlanFields) (record : List Level8.CcStep) : Level10.Live.Plan :=
  ⟨fields, record.mapM StepRecord.ofStep⟩
private def forest (openPlan closedPlan : Level10.Live.Plan) : Forest :=
  .cons (.crewrite openPlan (stops openChildren)) (.cons (stop unchanged)
    (one (.crewrite closedPlan (stops closedChildren))))
private def slow : Waterfall.Extras :=
  ⟨forest (slowPlan openFields openRecord) (slowPlan closedFields closedRecord), "LIVE",
    tuple [.symbol "CREWRITE"], 1, 4, false, false⟩
private def fast : Waterfall.Extras :=
  { slow with
    records := forest (fastPlan openFields) (fastPlan closedFields)
    strategy := tuple [.symbol "CREWRITE-ONCE"]
    cfast := true }

private def primitive : Extras := .inherited (.inherited (.inherited (.inherited
  (.inherited (.inherited .none)))))
private def leaves (goals : Goals) : List Core :=
  goals.map fun row => .node .axiom (claimOf row) [] primitive
private def root (extras : Waterfall.Extras) (old current : Goals) (claim : Formula)
    (children : List Core) : Core :=
  .node Envelope.localMethod claim children
    (.skeleton (.step current (.waterfall extras) (.original old)))
private def input (worlds : List World) (node : Core) : Appeal :=
  ⟨"LEVEL11.PROOFP", node.claim, [], some ⟨[], worlds, node⟩⟩
private def expand (child : Core) : Core :=
  .node .expansion (.por (literal a) child.claim) [child] primitive
private def mixed (extras : Waterfall.Extras) (goals : Goals) (children : List Core) : Appeal :=
  input worlds (expand (root extras old goals (claimOf closedFields.original) children))

-- The open record consumes its reverse-order prime before two forces.
-- The closed record consumes only a force from before the closing step.
-- An unchanged two-literal clause stays in the frontier in forward order.
#guard Waterfall.recompute ctx worlds slow old == some slow.records
#guard Waterfall.recompute ctx worlds fast old == some fast.records
#guard proofp ctx (mixed slow current (leaves current))
#guard proofp ctx (mixed fast current (leaves current))
#guard !(proofp ctx (mixed slow current ((leaves openChildren.reverse) ++ leaves ([unchanged] ++ closedChildren))))
#guard !(proofp ctx (mixed fast current (leaves current.dropLast)))
#guard !(proofp ctx (input worlds.reverse (root fast old current (claimOf closedFields.original) (leaves current))))

private def badSlow : Waterfall.Extras :=
  { slow with records := forest (slowPlan openFields openRecord.reverse) (slowPlan closedFields closedRecord) }
#guard !(proofp ctx (mixed badSlow current (leaves current)))
private def wrongFields : Level10.PlanFields := { openFields with forced := openFields.forced.reverse }
#guard !(proofp ctx (mixed { fast with
  records := forest (fastPlan wrongFields) (fastPlan closedFields) } current (leaves current)))
private def wrongOrder : Goals := [openFields.prime, forcedClause (forceAt early), forcedClause (forceAt late)]
private def wrongChildren : Forest :=
  .cons (.crewrite (fastPlan openFields) (stops wrongOrder)) (.cons (stop unchanged)
    (one (.crewrite (fastPlan closedFields) (stops closedChildren))))
#guard !(proofp ctx (mixed { fast with records := wrongChildren } wrongChildren.frontier
  (leaves wrongChildren.frontier)))

example (accepted : proofp ctx (mixed slow current (leaves current)) = true) :
    ∃ proof, Level1.level.Accepts ctx proof (mixed slow current (leaves current)).claim :=
  check_witness (input := mixed slow current (leaves current)) (accepts_iff.mpr ⟨accepted, rfl⟩)

-- Genuine FAIL reaches the split at the same depth for both variants.
private def closed : Clause := [a, unary "NOT" a]
private def splitClosed := Waterstep.node "SPLIT" closed (Waterfall.splitExtras ⟨false, 1, 1⟩) .nil
private def failThenSplit (tag : String) : Waterfall.Extras :=
  ⟨one splitClosed, "LIVE", tuple [.symbol tag, .symbol "NOLIFT-SPLIT"], 1, 4, true, true⟩
#guard proofp ctx (input worlds (root (failThenSplit "CREWRITE") [closed] [] (claimOf closed) []))
#guard proofp ctx (input worlds (root (failThenSplit "CREWRITE-ONCE") [closed] [] (claimOf closed) []))

private def capped : Rule := { rule with hyps := [{ hyp with limitp := true }, hyp] }
private def cappedWorld : World := { world with theories := [("LIVE", ruleTheory capped)] }
#guard (Waterfall.recompute ctx [cappedWorld] (failThenSplit "CREWRITE") [closed]).isNone
#guard (Waterfall.recompute ctx [cappedWorld] (failThenSplit "CREWRITE-ONCE") [closed]).isNone

-- CREWRITE restarts the strategy at depth minus one. CREWRITE-ONCE
-- leaves the second rule unreachable when its strategy suffix is empty.
private def g := unary "G" a
private def h := unary "H" a
private def toG : Rule := ⟨"TO-G", "OUTSIDE", [], "IFF", unary "F" x, unary "G" x, [], []⟩
private def toH : Rule := ⟨"TO-H", "OUTSIDE", [], "IFF", unary "G" x, unary "H" x, [], []⟩
private def chainWorld : World :=
  { world with theories := [("LIVE", .node "F" .empty
    (.node "G" .empty .empty [("OUTSIDE", [toH])]) [("OUTSIDE", [toG])])] }
private def chainCtx : Context :=
  { ctx with
    axioms := [literal g, literal h] ++ ctx.axioms
    theorems := [toG.formula, toH.formula] ++ ctx.theorems }
private def first : Level10.Live.Plan := ⟨⟨[target], [g], "LIVE", []⟩, none⟩
private def second : Level10.Live.Plan := ⟨⟨[g], [h], "LIVE", []⟩, none⟩
private def chain (tag : String) (substeps : Forest) : Waterfall.Extras :=
  ⟨one (.crewrite first substeps), "LIVE", tuple [.symbol tag], 2, 4, true, true⟩
#guard proofp chainCtx (input [chainWorld] (root (chain "CREWRITE" (one (.crewrite second (stops [[h]]))))
  [[target]] [[h]] (literal target) (leaves [[h]])))
#guard proofp chainCtx (input [chainWorld] (root (chain "CREWRITE-ONCE" (stops [[g]]))
  [[target]] [[g]] (literal target) (leaves [[g]])))

-- CREWRITE-ONCE has enough depth for its suffix even when maximum depth
-- is one. CREWRITE consumes that depth and leaves the residual at STOP.
private def simplify : Rule := { toG with rhs := x }
private def splitWorld := { world with theories := [("LIVE", ruleTheory simplify)] }
private def afterRewrite : Clause := [unary "NOT" a, a]
private def beforeSplit : Clause := [target, unary "NOT" a]
private def splitCtx : Context :=
  { ctx with axioms := claimOf afterRewrite :: ctx.axioms, theorems := simplify.formula :: ctx.theorems }
private def splitPlan : Level10.Live.Plan := ⟨⟨beforeSplit, afterRewrite, "LIVE", []⟩, none⟩
private def suffix (tag : String) (row : Waterstep) : Waterfall.Extras :=
  ⟨one (.crewrite splitPlan (one row)), "LIVE", tuple [.symbol tag, .symbol "NOLIFT-SPLIT"], 1, 4, true, true⟩
private def splitAfter := Waterstep.node "SPLIT" afterRewrite (Waterfall.splitExtras ⟨false, 1, 1⟩) .nil
#guard proofp splitCtx (input [splitWorld] (root (suffix "CREWRITE-ONCE" splitAfter)
  [beforeSplit] [] (claimOf beforeSplit) []))
#guard proofp splitCtx (input [splitWorld] (root (suffix "CREWRITE" (stop afterRewrite))
  [beforeSplit] [afterRewrite] (claimOf beforeSplit) (leaves [afterRewrite])))

#print axioms Level10.Live.build_from_checked
#print axioms Rewrite.Conditional.live_row_witness
#print axioms Rewrite.Conditional.TacticPlan.progressed_spec
#print axioms Waterfall.runForest_spec
#print axioms Waterfall.backward_witness
#print axioms Skeleton.history_witness
#print axioms check_witness
#print axioms check_sound

end Silmaril.Milawa.Level11.Mixed.WaterfallCrewriteTests
