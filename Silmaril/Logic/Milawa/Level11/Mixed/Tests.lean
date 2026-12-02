module

import Silmaril.Logic.Milawa.Level11.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Logic.Milawa.Level8.Mixed.Thms
meta import Silmaril.Logic.Milawa.Level11.Mixed.Defs
meta import Silmaril.Logic.Milawa.Level10.Mixed.Defs
meta import Silmaril.Logic.Milawa.Level8.Mixed.Defs

namespace Silmaril.Milawa.Level11.Mixed.Tests

set_option maxRecDepth 4096

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def d : Term := .var "D"
private def z : Term := .quote (.nat 0)
private def closed : Clause := [a, unary "NOT" a]
private def closedGoal := Formula.por (literal a) (literal (unary "NOT" a))
private def contradiction := Formula.por (literal b) (literal z)
private def tail : Goals := [[b, z], [d], [b, z]]
private def history : Skeleton :=
  .step tail (.splitFirst ⟨⟨false, 0, 0⟩, 0⟩) (.original (closed :: tail))

private def world : World := { index := 8, assmSecondaryp := true }
private def plan : Level10.Live.Plan := ⟨⟨[b, z], [], "DEFAULT", []⟩, none⟩

private def base : Context :=
  { arities := Envelope.Source.fixedArities ++ [("F", 1), ("G", 1)]
    axioms := Envelope.Source.axiomGates ++ [literal d]
    theorems := Envelope.Source.theoremGates ++ [contradiction] }

private def baseExtras : Level8.Mixed.Extras :=
  .inherited (.inherited (.inherited .none))
private def inherit8 (extras : Level8.Mixed.Extras) : Extras :=
  .inherited (.inherited (.inherited extras))

private def axiomLeaf (f : Formula) : Core := .node .axiom f [] (inherit8 baseExtras)
private def thmLeaf (f : Formula) : Core := .node .theorem f [] (inherit8 baseExtras)

private def contraCore : Core :=
  .node Level10.Wrapper.localMethod contradiction [] (.inherited (.crewrite ⟨8, plan⟩))

private def children : List Core := [contraCore, axiomLeaf (literal d), thmLeaf contradiction]

private def skeleton (claim : Formula) (history : Skeleton) (children : List Core) : Core :=
  .node Envelope.localMethod claim children (.skeleton history)

private def expand (child : Core) : Core :=
  .node .expansion (.por (literal b) child.claim) [child] (inherit8 baseExtras)

private def envelope (defs : List Definition) (worlds : List World) (core : Core) : Appeal :=
  ⟨"LEVEL11.PROOFP", core.claim, [], some ⟨defs, worlds, core⟩⟩

private def splitRoot : Core := skeleton closedGoal history children
private def mixed : Appeal := envelope [] [world] (expand splitRoot)

-- SPLIT-FIRST discharges the length-zero row. The checked input vector
-- still contains two copies of the same formula on either side of D.
example : history.runtimeSupported = false := by decide +kernel
example : children.map Level9.Mixed.Tree.claim = [contradiction, literal d, contradiction] :=
  by decide +kernel
example : proofp base mixed = true := by decide +kernel

example : ∃ proof, Level1.level.Accepts base proof mixed.claim :=
  check_witness (input := mixed) (accepts_iff.mpr ⟨by decide +kernel, rfl⟩)

example : proofp base (envelope [] [world] (skeleton closedGoal history
    [contraCore, thmLeaf contradiction, axiomLeaf (literal d)])) = false := by decide +kernel
example : proofp base (envelope [] [world]
    (skeleton closedGoal history [contraCore, axiomLeaf (literal d)])) = false := by decide +kernel
example : proofp base (envelope [] [world]
    (skeleton closedGoal history [axiomLeaf contradiction, axiomLeaf (literal d), thmLeaf contradiction])) =
    false := by decide +kernel
example : proofp base (envelope [] [] splitRoot) = false := by decide +kernel
example : proofp base { mixed with method := "LEVEL10.PROOFP" } = false := by decide +kernel
example : proofp { base with arities := ("CONS", 0) :: base.arities } mixed = false :=
  by decide +kernel
example : proofp base (envelope [] [world] (.node Envelope.localMethod closedGoal children
    .malformed)) = false := by decide +kernel

-- A Level 10 parent consumes an immediate Level 11 conclusion. A forwarded
-- Level 1 leaf with the same claim cannot supply this residual.
private def parentWorld : World := { index := 9 }
private def upperPlan : Level10.Live.Plan := ⟨⟨[b, d], [d, b], "DEFAULT", []⟩, none⟩
private def upperGoal := Formula.por (literal b) (literal d)
private def upperResidual := Formula.por (literal d) (literal b)
private def upperHistory : Skeleton :=
  .step ([d, b] :: tail) (.splitFirst ⟨⟨false, 0, 0⟩, 0⟩)
    (.original (closed :: [d, b] :: tail))
private def upperCtx : Context := { base with theorems := upperResidual :: base.theorems }
private def upperChild := skeleton upperResidual upperHistory (thmLeaf upperResidual :: children)
private def upper (child : Core) : Core :=
  .node Level10.Wrapper.localMethod upperGoal [child] (.inherited (.crewrite ⟨9, upperPlan⟩))

#guard proofp upperCtx (envelope [] [parentWorld, world] (upper upperChild))
#guard !(proofp upperCtx (envelope [] [parentWorld, world] (upper (axiomLeaf upperResidual))))

private def lowerOnly : Level10.Mixed.Appeal :=
  ⟨"LEVEL11.PROOFP", contradiction, [],
    some ⟨[], [world], .node Level10.Wrapper.localMethod contradiction [] (.crewrite ⟨8, plan⟩)⟩⟩

example : Level10.Mixed.level.Accepts base { lowerOnly with method := "LEVEL10.PROOFP" }
    contradiction :=
  proofp_level10 (input := lowerOnly) (by decide +kernel)

private def falseDef : Definition := ⟨"F", ["X"], .quote .nil⟩
private def trueDef : Definition := ⟨"F", ["X"], .quote .truth⟩
private def ambientDef : Definition := ⟨"G", ["X"], c⟩
private def groundWorld : World :=
  { index := 1, urwn := 1, depth := 2, defs := [falseDef, trueDef] }
private def groundTerm : Term := unary "F" (.quote .truth)
private def worldGoal := Formula.por (literal groundTerm) (literal a)
private def worldResidual := Formula.por (literal (.quote .nil)) (literal a)
private def groundTrace : Level8.Trace :=
  .ground ⟨⟨[], []⟩, groundTerm, .quote .truth, true⟩ 2
private def groundCtx : Context :=
  { base with
    definitions := [ambientDef]
    axioms := base.axioms ++ [falseDef.equation, trueDef.equation, worldResidual] }

private def traceCore : Core :=
  .node (.ofName "RW.COMPILE-TRACE") groundTrace.formula [] (inherit8 (.compileTrace groundTrace))
private def worldCore : Core :=
  .node Level9.Wrapper.localMethod worldGoal [axiomLeaf worldResidual]
    (.inherited (.inherited (.urewrite ⟨[groundTerm, a], [.quote .nil, a], "DEFAULT", 1⟩)))

-- Both scopes use F's first equation, with different values. The separate
-- local Wrapper.StaticFacts would also check the caller's unrelated G spine.
example : Wrapper.staticOk groundCtx [groundWorld] = false := by decide +kernel
example : proofp groundCtx (envelope [trueDef, falseDef] [groundWorld] splitRoot) = false :=
  by decide +kernel
#guard proofp groundCtx (envelope [trueDef, falseDef] [groundWorld] traceCore)
#guard !(proofp groundCtx (envelope [falseDef, trueDef] [groundWorld] traceCore))
#guard proofp groundCtx (envelope [trueDef, falseDef] [groundWorld] worldCore)
#guard !(proofp groundCtx (envelope [trueDef, falseDef]
  [{ groundWorld with defs := [trueDef, falseDef] }] worldCore))

private def mixedCtx : Context := { base with definitions := [ambientDef] }

example : Wrapper.staticOk mixedCtx [world] = false ∧ proofp mixedCtx mixed = true :=
  by decide +kernel

example : ∃ proof, Level1.level.Accepts mixedCtx proof mixed.claim :=
  check_witness (input := mixed) (accepts_iff.mpr ⟨by decide +kernel, rfl⟩)

-- Inherited appeals supply the STOP claims. The expansion above this
-- node consumes the rebuilt WATERFALL root.
private def wfWorld : World := { world with liftlimit := 1, splitlimit := 1 }
private def iteClause : Clause := [unary "F" (ifTerm a b c)]
private def bounded : Split.Options := ⟨true, 1, 1⟩
private def noLift : Split.Options := ⟨false, 1, 1⟩
private def leftRow : Clause := [unary "NOT" a, unary "F" b]
private def rightRow : Clause := [a, unary "F" c]
private def leftClaim := Formula.por (literal (unary "NOT" a)) (literal (unary "F" b))
private def rightClaim := Formula.por (literal a) (literal (unary "F" c))
private def tactics : Object :=
  .cons (.symbol "NOLIFT-SPLIT") (.cons (.symbol "SPLIT") .nil)

private def wfTail : Goals := [[b, d], [d], [b, d]]
private def wfRecords : Waterfall.Forest :=
  .cons (.node "SPLIT" closed (Waterfall.splitExtras noLift) .nil)
    (.cons (.node "SPLIT" iteClause (Waterfall.splitExtras bounded)
      (.cons (Waterfall.stop leftRow) (.cons (Waterfall.stop rightRow) .nil)))
      (wfTail.foldr (fun row rest => .cons (Waterfall.stop row) rest) .nil))
private def wfExtras : Waterfall.Extras := ⟨wfRecords, "DEFAULT", tactics, 1, 8, true, false⟩
private def wfCurrent : Goals := leftRow :: rightRow :: wfTail
private def wfHistory (extras : Waterfall.Extras) : Skeleton :=
  let prior := .step wfCurrent (.waterfall extras) (.original (closed :: iteClause :: wfTail))
  .step wfCurrent (.world .simpleChangeWorld) prior
private def wfStopChildren : List Core :=
  [thmLeaf upperGoal, axiomLeaf (literal d), thmLeaf upperGoal]
private def wfChildren : List Core := thmLeaf leftClaim :: thmLeaf rightClaim :: wfStopChildren
private def wfCtx : Context :=
  { base with theorems := [leftClaim, rightClaim, upperGoal, upperResidual] ++ base.theorems }
private def wfWorlds : List World := [wfWorld, parentWorld]
private def wfCore := skeleton closedGoal (wfHistory wfExtras) wfChildren
private def wfInput := envelope [] wfWorlds (expand wfCore)

#guard Waterfall.recompute wfCtx wfWorlds wfExtras (closed :: iteClause :: wfTail) == some wfRecords

private theorem wfAccepted : proofp wfCtx wfInput = true := by cbv
example : ∃ proof, Level1.level.Accepts wfCtx proof wfInput.claim :=
  check_witness (input := wfInput) (accepts_iff.mpr ⟨wfAccepted, rfl⟩)

example : proofp wfCtx (envelope [] wfWorlds (skeleton closedGoal (wfHistory wfExtras)
    (thmLeaf rightClaim :: thmLeaf leftClaim :: wfStopChildren))) = false := by decide +kernel
example : proofp wfCtx (envelope [] wfWorlds
    (skeleton closedGoal (wfHistory wfExtras) wfChildren.dropLast)) = false := by decide +kernel

-- A shadowed world with different bounds must not supply the split options.
example : proofp wfCtx (envelope [] [world, wfWorld, parentWorld] wfCore) = false := by decide +kernel
example : proofp wfCtx (envelope [] [wfWorld, world, parentWorld] wfCore) = true := by cbv

-- The same STOP position also accepts a live Level 10 producer.
#guard proofp wfCtx (envelope [] wfWorlds (skeleton closedGoal (wfHistory wfExtras)
  [thmLeaf leftClaim, thmLeaf rightClaim, upper (thmLeaf upperResidual),
    axiomLeaf (literal d), thmLeaf upperGoal]))

private def reachedRewrite : Waterfall.Extras :=
  { wfExtras with strategy := .cons (.symbol "CREWRITE") tactics }
example : proofp wfCtx (envelope [] wfWorlds
    (skeleton closedGoal (wfHistory reachedRewrite) wfChildren)) = false := by decide +kernel

#print axioms Envelope.SourceContext.toInduct
#print axioms Envelope.SourceContext.toFertilize
#print axioms Envelope.SourceContext.toConditionalEqsubst
#print axioms Envelope.SourceContext.toElim
#print axioms Envelope.SourceContext.toCompilerContext
#print axioms Envelope.SourceContext.localStaticOk
#print axioms Envelope.SourceContext.historyBridges
#print axioms Envelope.compilerSkeletonOk_iff
#print axioms proofp_level10
#print axioms step_inherited
#print axioms step_skeleton_iff
#print axioms skeleton_witness
#print axioms check_step_derives
#print axioms check_tree_derives
#print axioms accepts_iff
#print axioms check_witness
#print axioms level_contract
#print axioms check_sound

end Silmaril.Milawa.Level11.Mixed.Tests
