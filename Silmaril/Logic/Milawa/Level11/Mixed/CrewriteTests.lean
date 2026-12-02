module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level11.History.Thms
import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs
meta import Silmaril.Logic.Milawa.Level10.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.CrewriteTests

open Rewrite (forcedClauses)
open Rewrite.Conditional (Plan)
open ClauseRewrite.Live (application failTrace forceTrace StepRecord)

set_option maxRecDepth 4096

private def a : Term := .var "A"
private def x : Term := .var "X"
private def z : Term := .var "Z"
private def target : Term := unary "F" a
private def rule : Rule :=
  ⟨"CONDITIONAL", "OUTSIDE", [⟨x, .weak, false, 0⟩], "IFF", unary "F" x, x, [], []⟩

private def world : World :=
  { index := 4, forcingp := true, blimit := 1
    theories := [("LIVE", .node "F" .empty .empty [("OUTSIDE", [rule])]), ("LIVE", .empty)] }

private def shadow : World := { world with theories := [] }
private def forceAt (last : Term) : Formula := (forceTrace ⟨[last], []⟩ a).formula

private def openRecord : List Level8.CcStep :=
  let lastBox : Level8.Hypbox := ⟨[], [a]⟩
  let firstBox : Level8.Hypbox := ⟨[z], []⟩
  [⟨z, lastBox, .rewrite (failTrace lastBox z true)⟩,
    ⟨target, firstBox, .rewrite (.conditionalRule (application firstBox target true rule [("X", a)])
      [forceTrace firstBox a])⟩]

private def openPlan : Level10.Live.Plan :=
  ⟨⟨[target, z], [z, a], "LIVE", [forceAt z]⟩, openRecord.mapM StepRecord.ofStep⟩
private def closedPlan : Level10.Live.Plan :=
  ⟨⟨[target, trueTerm], [], "LIVE", [forceAt trueTerm]⟩, none⟩
private def plans : List Plan := [.live openPlan, .failed [z], .live closedPlan, .live openPlan]
private def oldAll : Goals := [[target, z], [z], [target, trueTerm], [target, z]]
private def residuals : Goals := [[z, a], [z], [z, a]]
private def allGoals : Goals := residuals ++ forcedClauses [forceAt trueTerm, forceAt z]
private def tail : Goals := forcedClauses [forceAt z] ++ [[z]]
private def firstGoals : Goals := [[z, a]] ++ tail ++ forcedClauses [forceAt z]

private def claimOf (clause : Clause) : Formula := (clauseFormula clause).getD (literal nilTerm)

private def base : Context :=
  { arities := Envelope.Source.fixedArities ++ [("F", 1)]
    axioms := Envelope.Source.axiomGates ++ allGoals.map claimOf ++ [literal trueTerm]
    theorems := Envelope.Source.theoremGates ++ [rule.formula] }

private def primitive : Extras := .inherited (.inherited (.inherited (.inherited
  (.inherited (.inherited .none)))))
private def ax (f : Formula) : Core := .node .axiom f [] primitive
private def leaves (goals : Goals) : List Core := goals.map (ax ∘ claimOf)

private def skeleton (claim : Formula) (history : Skeleton) (children : List Core) : Core :=
  .node Envelope.localMethod claim children (.skeleton history)

private def input (worlds : List World) (core : Core) (defs : List Definition := []) : Appeal :=
  ⟨"LEVEL11.PROOFP", core.claim, [], some ⟨defs, worlds, core⟩⟩

private def first (plan : Plan) (goals : Goals) (children : List Core) : Core :=
  skeleton (claimOf [target, z])
    (.step goals (.crewriteFirst 4 plan) (.original ([target, z] :: tail))) children

private def all (goals : Goals) (children : List Core) : Core :=
  skeleton (claimOf [target, trueTerm])
    (.step goals (.crewriteAll 4 plans) (.original oldAll)) children

private def expand (child : Core) : Core :=
  .node .expansion (.por (literal a) child.claim) [child] primitive

-- The open slow record consumes one residual. The first copy of the forced
-- clause lies in the untouched tail. The second is the forced child.
example : openPlan.record.isSome = true := by decide +kernel
#guard proofp base (input [world, shadow] (expand (first (.live openPlan) firstGoals (leaves firstGoals))))
#guard !(proofp base (input [shadow, world] (first (.live openPlan) firstGoals (leaves firstGoals))))
#guard !(proofp base (input [world] (first
  (.live { openPlan with record := openPlan.record.map List.reverse }) firstGoals (leaves firstGoals))))
#guard !(proofp base (input [world] (first (.live openPlan) firstGoals (leaves firstGoals.dropLast))))
private def wrongForcePlan : Level10.Live.Plan :=
  { openPlan with fields := { openPlan.fields with forced := [forceAt trueTerm] } }
private def wrongForceGoals : Goals := [[z, a]] ++ tail ++ forcedClauses [forceAt trueTerm]
#guard !(proofp base (input [world] (first (.live wrongForcePlan) wrongForceGoals (leaves wrongForceGoals))))
#guard !(proofp base (input [world] (first (.failed [target, z]) ([target, z] :: tail)
  (leaves ([target, z] :: tail)))))

-- ALL preserves the failed residual, consumes no residual for the closed
-- fast row, and keeps the last occurrences of its cross-row forces.
#guard proofp base (input [world] (all allGoals (leaves allGoals)))
private def wrongOrder : Goals := residuals ++ forcedClauses [forceAt z, forceAt trueTerm]
#guard !(proofp base (input [world] (all wrongOrder (leaves wrongOrder))))
#guard !(proofp base (input [world] (all allGoals (leaves wrongOrder))))
#guard !(proofp base (input [world] (all (allGoals ++ forcedClauses [forceAt z])
  (leaves (allGoals ++ forcedClauses [forceAt z])))))

-- The selected world's first definition returns NIL. The envelope and
-- caller spines start with a different equation for the same symbol.
private def nilDef : Definition := ⟨"F", ["X"], nilTerm⟩
private def trueDef : Definition := ⟨"F", ["X"], trueTerm⟩
private def groundWorld : World := { index := 5, rwn := 1, depth := 2, defs := [nilDef, trueDef] }
private def groundTerm := unary "F" trueTerm
private def groundResidual : Clause := [a, nilTerm]
private def groundCtx : Context :=
  { base with
    definitions := [trueDef]
    axioms := base.axioms ++ [nilDef.equation, trueDef.equation, claimOf groundResidual] }
private def groundPlan : Level10.Live.Plan :=
  ⟨⟨[groundTerm, a], groundResidual, "DEFAULT", []⟩, none⟩
private def groundCore : Core :=
  skeleton (claimOf [groundTerm, a])
    (.step [groundResidual] (.crewriteFirst 5 (.live groundPlan)) (.original [[groundTerm, a]]))
    (leaves [groundResidual])

#guard proofp groundCtx (input [groundWorld] groundCore [trueDef, nilDef])
#guard !(proofp groundCtx (input [{ groundWorld with defs := [trueDef, nilDef] }] groundCore
  [trueDef, nilDef]))

-- The consolidated lower producer now computes the general IF trace.
private def ifClause : Clause := [ifTerm a x z]
private def ifCtx : Context := { base with axioms := claimOf ifClause :: base.axioms }
private def ifPlan : Level10.Live.Plan := ⟨⟨ifClause, ifClause, "LIVE", []⟩, none⟩
#guard proofp ifCtx (input [world] (skeleton (claimOf ifClause)
  (.step [ifClause] (.crewriteFirst 4 (.live ifPlan)) (.original [ifClause]))
  (leaves [ifClause])))

-- A lower initial contradiction closes the first row. A WATERFALL
-- NOLIFT-SPLIT then closes the untouched row in the same history.
private def contradiction : Clause := [a, .quote (.nat 0)]
private def splitClosed : Clause := [a, unary "NOT" a]
private def jointWorld : World := { index := 8, assmSecondaryp := true }
private def contradictionPlan : Level10.Live.Plan := ⟨⟨contradiction, [], "DEFAULT", []⟩, none⟩
private def jointOptions : Split.Options := ⟨false, jointWorld.liftlimit, jointWorld.splitlimit⟩
private def waterfall : Waterfall.Extras :=
  ⟨.cons (.node "SPLIT" splitClosed (Waterfall.splitExtras jointOptions) .nil) .nil,
    "DEFAULT", .cons (.symbol "NOLIFT-SPLIT") .nil, 1, 8, true, false⟩
private def joint : Appeal :=
  let previous := Skeleton.step [splitClosed] (.crewriteFirst 8 (.live contradictionPlan))
    (.original [contradiction, splitClosed])
  input [jointWorld] (expand (skeleton (claimOf contradiction) (.step [] (.waterfall waterfall) previous) []))

private theorem jointAccepted : proofp base joint = true := by cbv
example : ∃ proof, Level1.level.Accepts base proof joint.claim :=
  check_witness (input := joint) (accepts_iff.mpr ⟨jointAccepted, rfl⟩)

#print axioms Rewrite.Conditional.mixedFirst_witness
#print axioms Rewrite.Conditional.mixedAll_witness
#print axioms Level10.Mixed.crewrite_record_of_guard
#print axioms Skeleton.history_witness
#print axioms Envelope.SourceContext.historyBridges
#print axioms check_witness
#print axioms check_sound

end Silmaril.Milawa.Level11.Mixed.CrewriteTests
