module

import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Logic.Milawa.Level9.Mixed.Thms
import Silmaril.Logic.Milawa.Level8.Mixed.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Defs
meta import Silmaril.Logic.Milawa.Level10.Mixed.Defs
meta import Silmaril.Logic.Milawa.Level9.Mixed.Defs
meta import Silmaril.Logic.Milawa.Level8.Mixed.Defs

namespace Silmaril.Milawa.Level10.Mixed.Tests

open Level8 (CcStep Hypbox binary literal nilTerm notTerm Trace truthTerm)
open ClauseRewrite.Live (StepRecord failTrace forceTrace application eqTrans1)

set_option maxRecDepth 4096

private def x : Term := .var "X"
private def a : Term := .var "A"
private def b : Term := .var "B"
private def z : Term := .var "Z"
private def unary (name : String) (arg : Term) : Term := .call name (.cons arg .nil)

private def base : Context :=
  { arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1), ("D", 1)]
    axioms := Wrapper.Source.axiomGates
    theorems := Wrapper.Source.theoremGates }

private def inherited8 : Level8.Mixed.Extras :=
  .inherited (.inherited (.inherited .none))

private def inherit (f : Level8.Mixed.Extras) : Extras := .inherited (.inherited f)
private def axiomLeaf (f : Formula) : Core := .node .axiom f [] (inherit inherited8)

private def envelope (defs : List Definition) (worlds : List World) (core : Core) : Appeal :=
  ⟨"LEVEL10.PROOFP", core.claim, [], some ⟨defs, worlds, core⟩⟩

-- The live world and the envelope bind D differently. The caller's
-- definitions have a third order, and the live axioms certify all equations.
private def defFalse : Definition := ⟨"D", ["X"], nilTerm⟩
private def defTrue : Definition := ⟨"D", ["X"], truthTerm⟩
private def worldDefs : List Definition := [defFalse, defTrue]
private def envDefs : List Definition := [defTrue, defFalse]
private def groundWorld : World := { index := 1, urwn := 1, depth := 2, defs := worldDefs }
private def groundTerm : Term := unary "D" truthTerm
private def groundGoal : Formula := .por (literal groundTerm) (literal a)
private def residual : Formula := .por (literal nilTerm) (literal a)
private def groundCtx : Context :=
  { base with definitions := [defTrue], axioms := base.axioms ++ [residual] ++
      worldDefs.map Definition.equation }

private def uMethod := Level9.Wrapper.localMethod
private def uExtras : Level9.Wrapper.UrewriteExtras :=
  ⟨[groundTerm, a], [nilTerm, a], "DEFAULT", 1⟩
private def lower9 (claim : Formula) : Level9.Mixed.Core :=
  .node uMethod groundGoal [.node .axiom claim [] (.inherited inherited8)] (.urewrite uExtras)
private def input9 (worlds : List World) (claim : Formula) : Level9.Mixed.Appeal :=
  ⟨"LEVEL9.PROOFP", groundGoal, [], some ⟨envDefs, worlds, lower9 claim⟩⟩

#guard Level9.Mixed.proofp groundCtx (input9 [groundWorld] residual)
#guard !(Level9.Mixed.proofp groundCtx (input9 [groundWorld] (.por (literal a) (literal nilTerm))))
#guard !(Level9.Mixed.proofp groundCtx (input9 [{ groundWorld with defs := envDefs }] residual))
#guard !(Level9.Mixed.proofp { groundCtx with axioms := groundCtx.axioms.erase residual }
  (input9 [groundWorld] residual))

#guard
  let live := Level9.Mixed.worldContext groundCtx [groundWorld] 1
  ((Level9.Live.compute live [groundWorld] 1 "DEFAULT" uExtras.original).bind fun result =>
    result.build live uExtras.result (.node .axiom residual [] .none)).any fun proof =>
      proof.claim == groundGoal && proof.checkTree groundCtx

private def inheritedGround : Trace := .ground ⟨⟨[], []⟩, groundTerm, truthTerm, true⟩ 2
private def groundCore : Core :=
  .node (.ofName "RW.COMPILE-TRACE") inheritedGround.formula []
    (inherit (.compileTrace inheritedGround))

#guard proofp groundCtx (envelope envDefs [groundWorld] groundCore)
#guard !(proofp groundCtx (envelope worldDefs [groundWorld] groundCore))

private def target : Term := unary "F" a
private def rule : Rule :=
  ⟨"FORCING", "OUTSIDE", [⟨x, .weak, false, 0⟩, ⟨x, .weak, false, 0⟩], "IFF",
    unary "F" x, x, [], []⟩
private def ruleWorld : World :=
  { index := 3, blimit := 1, forcingp := true
    theories := [("LIVE", .node "F" .empty .empty [("OUTSIDE", [rule])])] }

private def original : List Term := [target, z, target]
private def prime : List Term := [a, z, a]
private def early : Hypbox := ⟨[z, target], []⟩
private def late : Hypbox := ⟨[], [z, a]⟩
private def forced (box : Hypbox) : Formula := (forceTrace box a).formula
private def rewrittenWith (selected : Rule) (box : Hypbox) : CcStep :=
  ⟨target, box, .rewrite (.conditionalRule (application box target true selected [("X", a)])
    [forceTrace box a, forceTrace box a])⟩

private def rewritten := rewrittenWith rule
private def middle : CcStep := ⟨z, ⟨[target], [a]⟩, .rewrite (failTrace ⟨[target], [a]⟩ z true)⟩
private def slowRecord : List CcStep := [rewritten late, middle, rewritten early]
private def openGoal := Formula.por (literal target) (.por (literal z) (literal target))
private def openResidual := Formula.por (literal a) (.por (literal z) (literal a))
private def openPlan : Live.Plan :=
  ⟨⟨original, prime, "LIVE", [forced late, forced early]⟩, none⟩
private def slowPlan : Live.Plan := { openPlan with record := slowRecord.mapM StepRecord.ofStep }
private def openCtx : Context :=
  { base with
    axioms := base.axioms ++ [openResidual, forced late, forced early]
    theorems := rule.formula :: base.theorems }

-- At active Level 10, a landed expansion has a Level 10 plan child,
-- whose residual is itself proved by a Level 9 node.
private def nested9 (child : Core) : Core :=
  .node uMethod openResidual [child] (.inherited (.urewrite ⟨prime, prime, "LIVE", 3⟩))

private def planNode (plan : Live.Plan) (children : List Core) : Core :=
  .node Wrapper.localMethod openGoal children (.crewrite ⟨3, plan⟩)

private def ordered : List Core :=
  [nested9 (axiomLeaf openResidual), axiomLeaf (forced late), axiomLeaf (forced early)]

private def expand (child : Core) : Core :=
  .node .expansion (.por (literal b) child.claim) [child] (inherit inherited8)

private def mixed : Appeal := envelope [] [ruleWorld] (expand (planNode slowPlan ordered))

example : slowPlan.record.isSome = true := by decide +kernel
example : ordered.map Level9.Mixed.Tree.claim = [openResidual, forced late, forced early] :=
  by decide +kernel
#guard proofp openCtx mixed
#guard proofp openCtx (envelope [] [ruleWorld] (planNode openPlan ordered))
#guard !(proofp openCtx (envelope [] [ruleWorld] (planNode openPlan ordered.reverse)))
#guard !(proofp openCtx (envelope [] [ruleWorld]
  (planNode openPlan (ordered ++ [axiomLeaf (forced early)]))))
#guard !(proofp openCtx (envelope [] [ruleWorld]
  (planNode { slowPlan with record := slowPlan.record.map List.reverse } ordered)))
#guard !(proofp openCtx (envelope [] [ruleWorld]
  (planNode openPlan (nested9 (axiomLeaf (literal a)) :: ordered.drop 1))))
#guard !(proofp { openCtx with theorems := base.theorems } mixed)
#guard proofp openCtx (envelope [] [{ ruleWorld with index := 4 }, ruleWorld] (planNode openPlan ordered))
#guard !(proofp openCtx
  (envelope [] [{ ruleWorld with theories := [] }, ruleWorld] (planNode openPlan ordered)))

#guard
  let live := Level9.Mixed.worldContext openCtx [ruleWorld] 3
  let proofs := ordered.map fun child => Level1.Appeal.node .axiom child.claim [] .none
  (Live.build live [ruleWorld] 3 slowPlan openGoal proofs).any fun proof =>
    proof.claim == openGoal && proof.checkTree openCtx

private def closingRule : Rule := { rule with rhs := truthTerm }
private def closingWorld : World :=
  { ruleWorld with theories := [("LIVE", .node "F" .empty .empty [("OUTSIDE", [closingRule])])] }
private def closedClaim : Formula := forced ⟨[], []⟩
private def closedPlan : Live.Plan := ⟨⟨[target], [], "LIVE", [closedClaim]⟩, none⟩
private def closedCtx : Context :=
  { base with
    axioms := closedClaim :: base.axioms
    theorems := closingRule.formula :: base.theorems }
private def closedCore (children : List Core) : Core :=
  .node Wrapper.localMethod (literal target) children (.crewrite ⟨3, closedPlan⟩)

#guard proofp closedCtx (envelope [] [closingWorld] (closedCore [axiomLeaf closedClaim]))
#guard !(proofp closedCtx
  (envelope [] [closingWorld] (closedCore [axiomLeaf (literal target), axiomLeaf closedClaim])))

private def zero : Term := .quote (.nat 0)
private def contraWorld : World := { index := 8, assmSecondaryp := true }
private def contraPlan : Live.Plan := ⟨⟨[a, zero], [], "DEFAULT", []⟩, none⟩
private def contraGoal := Formula.por (literal a) (literal zero)
private def contra : Appeal :=
  envelope [] [contraWorld] (.node Wrapper.localMethod contraGoal [] (.crewrite ⟨8, contraPlan⟩))

example : proofp base contra = true := by decide +kernel
example : ∃ witness, Level1.level.Accepts base witness contraGoal :=
  check_witness (input := contra) (accepts_iff.mpr ⟨by decide +kernel, rfl⟩)

private def contraParent : Appeal :=
  envelope [] [contraWorld] (expand (.node Wrapper.localMethod contraGoal [] (.crewrite ⟨8, contraPlan⟩)))

example : ∃ witness, Level1.level.Accepts base witness contraParent.claim :=
  check_witness (input := contraParent) (accepts_iff.mpr ⟨by decide +kernel, rfl⟩)

example : proofp base { contra with method := "LEVEL9.PROOFP" } = false := by decide +kernel
example : proofp base (envelope [] [contraWorld]
    (.node Wrapper.localMethod contraGoal [] (inherit inherited8))) = false := by decide +kernel
example : proofp base (envelope [] [contraWorld]
    (.node (.ofName "UNKNOWN") contraGoal [] (.crewrite ⟨8, contraPlan⟩))) = false := by decide +kernel

-- The bridge is the last seed inserted by the right fold. The slow record
-- stores the first contradiction after joining, including both ordered proofs.
private def joinWorld : World := { index := 16, assmDirectp := true }
private def ranked : Term := .quote (.symbol "S")
private def notIff (lhs rhs : Term) : Term := notTerm (binary "IFF" lhs rhs)
private def rightSeed : Level8.EqTrace.Tree := .node .directIff ⟨ranked, truthTerm, true⟩ []
private def bridgeSeed : Level8.EqTrace.Tree := .node .directIff ⟨nilTerm, ranked, true⟩ []
private def joined := eqTrans1 true bridgeSeed rightSeed
private def joinedBox : Hypbox :=
  ⟨[notIff nilTerm ranked, notIff ranked truthTerm, notIff nilTerm b], []⟩
private def joinedStep : CcStep := ⟨x, joinedBox, .contradiction joined⟩
private def joinedFields : PlanFields := ⟨x :: joinedBox.left, [], "DEFAULT", []⟩
private def joinedPlan (trace : Level8.EqTrace.Tree) : Live.Plan :=
  ⟨joinedFields, [⟨x, joinedBox, .contradiction trace⟩].mapM StepRecord.ofStep⟩
private def joinedInput (trace : Level8.EqTrace.Tree) : Appeal :=
  envelope [] [joinWorld]
    (.node Wrapper.localMethod joinedStep.originalGoal [] (.crewrite ⟨16, joinedPlan trace⟩))

example : (joinedPlan joined).record.isSome = true := by decide +kernel
example : proofp base (joinedInput joined) = true := by decide +kernel
example : ∃ witness, Level1.level.Accepts base witness joinedStep.originalGoal :=
  check_witness (input := joinedInput joined) (accepts_iff.mpr ⟨by decide +kernel, rfl⟩)

private def exchanged : Level8.EqTrace.Tree := .node .trans1 joined.ends [rightSeed, bridgeSeed]

example : (joinedPlan exchanged).record.isSome = true := by decide +kernel
example : proofp base (joinedInput exchanged) = false := by decide +kernel

private def unchangedIf : Term := Level8.ifTerm a b z
private def unchangedIfPlan : Live.Plan := ⟨⟨[unchangedIf], [unchangedIf], "LIVE", []⟩, none⟩
private def unchangedIfCtx : Context :=
  { openCtx with axioms := literal unchangedIf :: openCtx.axioms }
private def unchangedIfCore (children : List Core) : Core :=
  .node Wrapper.localMethod (literal unchangedIf) children (.crewrite ⟨3, unchangedIfPlan⟩)

-- A manually submitted FAST plan may leave the clause unchanged. The
-- tactic constructor can emit FAIL in this case, but the guard compares
-- the computed summary and exact residual.
#guard proofp unchangedIfCtx (envelope [] [ruleWorld]
  (unchangedIfCore [axiomLeaf (literal unchangedIf)]))
#guard !(proofp unchangedIfCtx (envelope [] [ruleWorld] (unchangedIfCore [])))

private def gate : Term := .call "GATE" .nil
private def allow : Definition := ⟨"GATE", [], truthTerm⟩
private def deny : Definition := ⟨"GATE", [], nilTerm⟩
private def skipRule : Rule := { rule with name := "SKIP", restrictions := [nilTerm] }
private def gatedRule : Rule := { rule with name := "GATED", restrictions := [gate] }
private def syntaxWorld : World :=
  { ruleWorld with
    defs := [allow, deny]
    depth := 2
    theories := [("LIVE", .node "F" .empty .empty [("OUTSIDE", [skipRule, gatedRule])])] }
private def syntaxCtx : Context :=
  { openCtx with
    arities := ("GATE", 0) :: openCtx.arities
    axioms := allow.equation :: deny.equation :: openCtx.axioms
    definitions := [deny, allow] }
private def syntaxPlan (selected : Rule) : Live.Plan :=
  let steps := [rewrittenWith selected late, middle, rewrittenWith selected early]
  { openPlan with record := steps.mapM StepRecord.ofStep }

-- The false first restriction falls through. The second uses the selected
-- world's first definition, and the slow record retains the actual rule.
#guard (syntaxPlan gatedRule).record.isSome
#guard proofp syntaxCtx (envelope [deny, allow] [syntaxWorld] (planNode (syntaxPlan gatedRule) ordered))
#guard proofp syntaxCtx (envelope [deny, allow] [syntaxWorld] (planNode openPlan ordered))
#guard !(proofp syntaxCtx
  (envelope [deny, allow] [syntaxWorld] (planNode (syntaxPlan skipRule) ordered)))
#guard !(proofp syntaxCtx (envelope [deny, allow] [{ syntaxWorld with defs := [deny, allow] }]
  (planNode (syntaxPlan gatedRule) ordered)))
#guard !(proofp syntaxCtx (envelope [deny, allow] [{ syntaxWorld with depth := 1 }]
  (planNode (syntaxPlan gatedRule) ordered)))
#guard !(proofp syntaxCtx (envelope [deny, allow] [syntaxWorld]
  (planNode (syntaxPlan gatedRule) [nested9 (axiomLeaf openResidual), axiomLeaf (forced early), axiomLeaf (forced late)])))

#guard
  let live := Level9.Mixed.worldContext syntaxCtx [syntaxWorld] 3
  let proofs := ordered.map fun child => Level1.Appeal.node .axiom child.claim [] .none
  (Live.build live [syntaxWorld] 3 (syntaxPlan gatedRule) openGoal proofs).any fun proof =>
    proof.claim == openGoal && proof.checkTree syntaxCtx

#print axioms Level8.Mixed.check_step_derives
#print axioms Level8.Mixed.rewrite_facts_of_guard
#print axioms Level8.Mixed.local_accepts_iff
#print axioms Level8.Mixed.sourceContext_local
#print axioms Level8.Mixed.traceArities_of_context
#print axioms Level8.Mixed.compatible_rewrites
#print axioms Level9.Mixed.worldContext_tables
#print axioms Level9.Mixed.worldContext_defs
#print axioms Level9.Mixed.worldContext_resolve
#print axioms Level9.Mixed.worldContext_derives_iff
#print axioms Level9.Mixed.tail_rewrite_facts
#print axioms Level9.Mixed.rewrite_batch_facts
#print axioms Level9.Mixed.urewrite_witness
#print axioms Level9.Mixed.step_inherited
#print axioms Level9.Mixed.check_step_derives
#print axioms Level9.Mixed.check_tree_derives
#print axioms Level9.Mixed.check_witness
#print axioms Level9.Mixed.level_contract
#print axioms Level9.Mixed.check_sound
#print axioms build_facts_of_guard
#print axioms crewrite_record_of_guard
#print axioms step_inherited
#print axioms crewrite_witness
#print axioms check_step_derives
#print axioms check_tree_derives
#print axioms accepts_iff
#print axioms check_witness
#print axioms level_contract
#print axioms check_sound

end Silmaril.Milawa.Level10.Mixed.Tests
