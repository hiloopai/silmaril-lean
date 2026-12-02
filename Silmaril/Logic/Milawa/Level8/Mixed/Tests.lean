module

import Silmaril.Logic.Milawa.Level8.Mixed.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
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

private theorem contextReady : Wrapper.SourceContext ctx :=
  (Wrapper.checkContext_iff ctx).mp (by decide +kernel)

example : inputsOk (localContext ctx [definition]) (.compileTrace assumptions) = true :=
  source_step_inputs (method := .ofName "RW.COMPILE-TRACE")
    (claim := assumptions.formula) (children := []) contextReady (by decide +kernel)

example : inputsOk (localContext ctx [definition]) (.ccstepList [contradiction]) = true :=
  source_step_inputs (method := .ofName "RW.CCSTEP-LIST-BLDR")
    (claim := contradiction.originalGoal) (children := []) contextReady (by decide +kernel)

private def nonquoted : CcStep := ⟨notTerm nilTerm, box, .rewrite (refl (notTerm nilTerm))⟩

example : level.check ctx (envelope (ccNode nonquoted [] [])) = some nonquoted.originalGoal :=
  by decide +kernel

#print axioms source_step_inputs
#print axioms checkStep_eq_sourceStep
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
