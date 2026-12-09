module

import Silmaril.Logic.Milawa.Level8.Mixed.Thms
import all Silmaril.Logic.Milawa.Level2.Rules.Defs
meta import Silmaril.Logic.Milawa.Defs
meta import Silmaril.Logic.Milawa.Level8.Defs
meta import Silmaril.Logic.Milawa.Level8.Mixed.Defs

namespace Silmaril.Milawa.Level8.Mixed.Tests

set_option maxRecDepth 4096

private def a : Term := .var "A"
private def b : Term := .var "B"
private def box : Hypbox := ⟨[], []⟩
private def definition : Definition := ⟨"F", ["X"], .var "X"⟩
private def ambient : Definition := ⟨"F", ["X"], truthTerm⟩
private def force (term : Term) : Trace := .leaf ⟨box, term, truthTerm, true⟩ .force
private def refl (term : Term) : Trace := .leaf ⟨box, term, term, true⟩ .fail

private def ctx : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1)]
  definitions := [ambient]
  axioms := Wrapper.Source.axiomGates ++ [definition.equation]
  theorems := Wrapper.Source.theoremGates ++ [(force a).formula, (force b).formula, (force truthTerm).formula]

private def envelope (core : Core) : Appeal :=
  ⟨"LEVEL8.PROOFP", core.claim, [], some ([definition], core)⟩

private def theoremLeaf (claim : Formula) : Core :=
  .node .theorem claim [] (.inherited (.inherited (.inherited .none)))

private def instantiate (child : Core) : Core :=
  .node .instantiation child.claim [child] (.inherited (.inherited (.inherited .none)))

private def traceNode (trace : Trace) (children : List Core) : Core :=
  .node (.ofName "RW.COMPILE-TRACE") trace.formula children (.compileTrace trace)

private def ccNode (first : CcStep) (rest : List CcStep) (children : List Core) : Core :=
  .node (.ofName "RW.CCSTEP-LIST-BLDR") (rest.getLast?.getD first).originalGoal children
    (.ccstepList (first :: rest))

private def split (child : Core) : Core :=
  .node (.ofName "CLAUSE.SPLIT-BLDR") (literal a) [child] (.inherited (.split ⟨false, 0, 0, [a]⟩))

private def forceTraceNode : Core :=
  let trace := force a
  traceNode trace [instantiate (theoremLeaf trace.formula)]

private def closed : CcStep := ⟨a, box, .rewrite (force a)⟩

private def openHead : CcStep :=
  let term := ifTerm b a nilTerm
  ⟨term, box, .rewrite (.specialIf ⟨box, term, a, true⟩ (.truth nilTerm .truth) (force b) (refl a))⟩

-- Trace above an instantiation and below another. The CCStep appears
-- below a genuine Level 7 split, which supplies the next CCStep's residual.
private def residual : Core := split (ccNode closed [] [instantiate forceTraceNode])
private def forced : Core := theoremLeaf (force b).formula
private def mixed : Core := ccNode openHead [] [residual, forced]

example : (ccstepPremises openHead []).ordered = [residual.claim, forced.claim] :=
  by decide +kernel

example : level.check ctx (envelope mixed) = some openHead.originalGoal := by decide +kernel

example : ∃ witness, Level1.level.Accepts ctx witness openHead.originalGoal :=
  check_witness (input := envelope mixed) (accepts_iff.mpr ⟨by decide +kernel, rfl⟩)

example : proofp ctx (envelope (ccNode openHead [] [forced, residual])) = false :=
  by decide +kernel

example : proofp ctx (envelope (ccNode openHead [] [forced])) = false :=
  by decide +kernel

private def invalidTraceChild : Core := traceNode (force a) []
private def invalidMixed : Core := ccNode openHead [] [
  split (ccNode closed [] [instantiate invalidTraceChild]), forced]

example : mixed.claim = invalidMixed.claim ∧ proofp ctx (envelope invalidMixed) = false :=
  by decide +kernel

private def forcedTwice : Trace :=
  .transitivity ⟨box, a, truthTerm, true⟩ (force a) (force truthTerm)

private def ordered : List Core := [instantiate forceTraceNode, theoremLeaf (force truthTerm).formula]

example : proofp ctx (envelope (traceNode forcedTwice ordered)) = true := by decide +kernel

example : proofp ctx (envelope (traceNode forcedTwice ordered.reverse)) = false := by decide +kernel

example : proofp ctx (envelope (.node (.ofName "RW.COMPILE-TRACE") (force a).formula []
    (.inherited (.inherited (.inherited .none))))) = false := by decide +kernel

example : proofp ctx (envelope (.node (.ofName "RW.CCSTEP-LIST-BLDR") closed.originalGoal []
    (.compileTrace (force a)))) = false := by decide +kernel

example : proofp ctx (envelope (.node (.ofName "RW.CCSTEP-LIST-BLDR") closed.originalGoal []
    (.ccstepList []))) = false := by decide +kernel

example : proofp ctx { envelope mixed with claim := residual.claim } = false := by decide +kernel
example : proofp ctx { envelope mixed with children := [mixed] } = false := by decide +kernel
example : proofp ctx { envelope mixed with method := "LEVEL7.PROOFP" } = false := by decide +kernel
example : proofp ctx { envelope mixed with extras := none } = false := by decide +kernel

private def quoteTwo : Term := .quote (.nat 2)
private def ground : Trace := .ground ⟨box, .call "F" (.cons quoteTwo .nil), quoteTwo, false⟩ 2
private def groundNode : Core := traceNode ground []

#guard !ground.guard ctx && ground.guard (localContext ctx [definition])
#guard level.check ctx (envelope (instantiate groundNode)) == some ground.formula
#guard !proofp ctx { envelope groundNode with extras := some ([ambient], groundNode) }
#guard !proofp ctx { envelope groundNode with extras := some ([], groundNode) }

private def eqBox : Hypbox := ⟨[notTerm (binary "EQUAL" a b)], []⟩
private def assumptions : Trace :=
  .assumptions ⟨eqBox, b, a, false⟩ (.node .primary ⟨a, b, false⟩ [])

example : level.check ctx (envelope (traceNode assumptions [])) = some assumptions.formula :=
  by decide +kernel

private def contradiction : CcStep :=
  ⟨a, ⟨[], [notTerm nilTerm, b]⟩, .contradiction (.node .negativeIff ⟨nilTerm, truthTerm, true⟩ [])⟩

#guard level.check ctx (envelope (ccNode contradiction [] [])) == some contradiction.originalGoal

private def nonquoted : CcStep := ⟨notTerm nilTerm, box, .rewrite (refl (notTerm nilTerm))⟩

example : level.check ctx (envelope (ccNode nonquoted [] [])) = some nonquoted.originalGoal :=
  by decide +kernel

private def ruleBox : Hypbox := ⟨[a], [b]⟩
private def forceUnder (box : Hypbox) (term : Term) : Trace :=
  .leaf ⟨box, term, truthTerm, true⟩ .force

private def application (hyps : List Hypothesis) : RuleTrace.Application :=
  let x := Term.var "X"
  let lhs := Term.call "F" (.cons x .nil)
  ⟨⟨ruleBox, lhs, truthTerm, true⟩,
    ⟨"RULE", "REWRITE", hyps, "EQUAL", lhs, truthTerm, [], []⟩, [("X", x)]⟩

private def uncondRule := application []
private def condRule := application ([a, b, a].map fun term => ⟨term, .strong, true, 5⟩)
private def conditional : Trace :=
  .conditionalRule condRule [forceUnder ruleBox a,
    .transitivity (forceUnder ruleBox b).header (forceUnder ruleBox b) (forceUnder ruleBox truthTerm),
    forceUnder ruleBox a]

private def reflUnder (box : Hypbox) (term : Term) : Trace :=
  .leaf ⟨box, term, term, true⟩ .fail

private def uncondSame : Trace :=
  .unconditionalIfSame ⟨box, ifTerm a truthTerm truthTerm, truthTerm, true⟩ a
    (refl truthTerm) (refl truthTerm)

private def uncondGeneral : Trace :=
  .rewriteIf ⟨box, ifTerm a a b, ifTerm truthTerm a b, true⟩ .unconditionalGeneral
    (force a) (refl a) (refl b)

private def thenBox := RewriteIf.prepend (notTerm truthTerm) ruleBox
private def elseBox := RewriteIf.prepend truthTerm ruleBox

private def condSame : Trace :=
  .rewriteIf ⟨ruleBox, ifTerm a a b, truthTerm, true⟩ .conditionalSame (forceUnder ruleBox a)
    (forceUnder thenBox a) (forceUnder elseBox b)

private def condGeneral : Trace :=
  .rewriteIf ⟨ruleBox, ifTerm a a b, ifTerm truthTerm a b, true⟩ .conditionalGeneral (forceUnder ruleBox a)
    (reflUnder thenBox a) (reflUnder elseBox b)

private def orderedChildren (trace : Trace) : List Core :=
  (keepLast trace.forced).map (fun goal => instantiate (theoremLeaf goal))

private def rewriteStep (trace : Trace) : CcStep := ⟨trace.header.lhs, trace.header.box, .rewrite trace⟩

private def builderContext (trace : Trace) : Context :=
  { ctx with theorems := [uncondRule.rule.formula, condRule.rule.formula] ++
      (ccstepPremises (rewriteStep trace) []).ordered ++ ctx.theorems }

-- For both builders, an inherited step checks a Level 8 child, and the
-- Level 8 node checks its ordered premises through inherited instantiation.
private def bothBuilders (trace : Trace) : Bool :=
  let step := rewriteStep trace
  let traceCore := instantiate (traceNode trace (orderedChildren trace))
  let ccCore := instantiate (ccNode step []
    ((ccstepPremises step []).ordered.map (fun goal => instantiate (theoremLeaf goal))))
  level.check (builderContext trace) (envelope traceCore) == some trace.formula &&
    level.check (builderContext trace) (envelope ccCore) == some step.originalGoal

#guard [Trace.unconditionalRule uncondRule, conditional, uncondSame, uncondGeneral, condSame,
  condGeneral].all bothBuilders

#guard keepLast conditional.forced == [truthTerm, b, a].map (fun term => (forceUnder ruleBox term).formula)
#guard !proofp (builderContext conditional) (envelope (traceNode conditional (orderedChildren conditional).reverse))
#guard !proofp (builderContext conditional)
  (envelope (ccNode (rewriteStep conditional) [] (orderedChildren conditional).reverse))
#guard !proofp { builderContext conditional with
    theorems := (builderContext conditional).theorems.erase condRule.rule.formula }
  (envelope (traceNode conditional (orderedChildren conditional)))
#guard !proofp (builderContext condSame) (envelope (traceNode condSame (orderedChildren condSame).reverse))

private def clausePair (left right : Term) : Formula := .por (literal left) (literal right)
private def c : Term := .var "C"
private def hyp : Term := notTerm nilTerm
private def leftEq : Formula := .pequal b hyp
private def rightEq : Formula := .pequal c a

private def inheritedContext : Context :=
  {ctx with axioms := leftEq :: rightEq :: ctx.axioms}

private def axiomLeaf (claim : Formula) : Core :=
  .node .axiom claim [] (.inherited (.inherited (.inherited .none)))

-- Cross every inherited dispatcher before returning the residual to Level 8.
private def allInherited (proper : Bool) : Core :=
  let leaf : Core :=
    .node (.ofName "RW.EQTRACE-CONTRADICTION-BLDR") (clausePair a hyp) []
      (.inherited (.inherited (.inherited
        (.eqtrace (.node "NEGATIVE-IFF" .iff nilTerm truthTerm [] true) ⟨[a], [hyp]⟩))))
  let simple : Core :=
    .node (.ofName "CLAUSE.SIMPLE-SPLIT-BLDR") (clausePair hyp a) [leaf]
      (.inherited (.inherited (.simpleSplit [hyp, a])))
  let cutoff : Core :=
    .node (.ofName Level4.LimsplitCutoff.methodName) (clausePair a hyp) [simple]
      (.inherited (.inherited (.inherited (.inherited (.limsplitCutoff ⟨[a], [hyp], proper⟩)))))
  let subset : Core :=
    .node (.ofName "BUILD.GENERIC-SUBSET") (clausePair hyp a) [cutoff]
      (.inherited (.inherited (.inherited (.inherited (.inherited
        (.subset [literal a, literal hyp] [literal hyp, literal a]))))))
  let update : Core :=
    .node (.ofName "CLAUSE.UPDATE-CLAUSE-BLDR") (clausePair b c)
      [subset, axiomLeaf leftEq, axiomLeaf rightEq] (.inherited (.inherited (.inherited .none)))
  let commute : Core :=
    .node (.ofName "BUILD.COMMUTE-OR") (clausePair c b) [update]
      (.inherited (.inherited (.inherited .none)))
  .node (.ofName "CLAUSE.SPLIT-BLDR") (clausePair b c) [commute]
    (.inherited (.split ⟨false, 0, 0, [b, c]⟩))

private def inheritedResidual : CcStep := rewriteStep (reflUnder ⟨[], [c]⟩ b)

private def throughAll (proper : Bool) : Appeal :=
  envelope (instantiate (ccNode inheritedResidual [] [allInherited proper]))

private theorem inheritedAccepted :
    level.check inheritedContext (throughAll true) = some (clausePair b c) := by decide +kernel

example : ∃ witness, Level1.level.Accepts inheritedContext witness (clausePair b c) :=
  check_witness (input := throughAll true) inheritedAccepted
example : level.check inheritedContext (throughAll false) = none := by decide +kernel

#print axioms compileTraceGuard_eq
#print axioms compileCcstepsGuard_eq
#print axioms compile_trace_witness
#print axioms compile_ccsteps_witness
#print axioms check_tree_derives
#print axioms accepts_iff
#print axioms check_witness
#print axioms level_contract
#print axioms check_sound

end Silmaril.Milawa.Level8.Mixed.Tests
