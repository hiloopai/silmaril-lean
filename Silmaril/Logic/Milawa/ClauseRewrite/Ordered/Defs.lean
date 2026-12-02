module

public import Silmaril.Logic.Milawa.ClauseRewrite.Defs
public import Silmaril.Logic.Milawa.Level8.Witness.Defs

@[expose] public section

namespace Silmaril.Milawa.ClauseRewrite

def Hypbox.toLevel8 (box : Hypbox) : Level8.Hypbox :=
  ⟨box.left, box.right⟩

/-- Relief of a variable at zero backchain limit with forcing enabled.
The unconditional rewrite fails in the empty box, then is weakened to the
current box for transitivity with FORCE. -/
def variableForce (box : Level8.Hypbox) (term : Term) : Level8.Trace :=
  let failHeader : Level8.TraceHeader := ⟨⟨[], []⟩, term, term, true⟩
  let result : Level8.TraceHeader := ⟨box, term, Level8.truthTerm, true⟩
  .transitivity result (.weakening { failHeader with box := box } (.leaf failHeader .fail))
    (.leaf result .force)

theorem variableForce_forced (box : Level8.Hypbox) (term : Term) :
    (variableForce box term).forced =
      [(Level8.TraceHeader.mk box term Level8.truthTerm true).formula] := rfl

/-- Translate only the trace tags shared with the Level 8 compiler. -/
def Trace.toLevel8 : Trace → Option Level8.Trace
  | .fail box lhs rhs iffp => some (.leaf ⟨box.toLevel8, lhs, rhs, iffp⟩ .fail)
  | .betaReduction box lhs rhs iffp => some (.leaf ⟨box.toLevel8, lhs, rhs, iffp⟩ .beta)
  | .lambdaEquivByArgs box lhs rhs iffp child => do
    let child ← child.toLevel8
    return .congruence ⟨box.toLevel8, lhs, rhs, iffp⟩ .lambdaEquivByArgs [child]
  | .transitivity box lhs rhs iffp first second => do
    let first ← first.toLevel8
    let second ← second.toLevel8
    return .transitivity ⟨box.toLevel8, lhs, rhs, iffp⟩ first second
  | .forcedRule .. => none
  | .forcedVariableRule box lhs rhs rule sigma hypotheses =>
    let box := box.toLevel8
    some (.conditionalRule ⟨⟨box, lhs, rhs, true⟩, rule, sigma⟩
      (hypotheses.map (variableForce box)))

def Step.toCcstep (step : Step) : Option Level8.CcStep := do
  let trace ← step.trace.toLevel8
  return ⟨step.lhs, step.box.toLevel8, .rewrite trace⟩

end Silmaril.Milawa.ClauseRewrite

namespace Silmaril.Milawa.OrderedRewrite

open Level8
open Level1 (Appeal)

structure Batch where
  first : CcStep
  rest : List CcStep

def Batch.ofList : List CcStep → Option Batch
  | [] => none
  | first :: rest => some ⟨first, rest⟩

def Batch.goal (steps : Batch) : Formula :=
  (steps.rest.getLast?.getD steps.first).originalGoal

def Batch.premises (steps : Batch) : RulePremises Formula :=
  ccstepPremises steps.first steps.rest

def Batch.guard (steps : Batch) (ctx : Context) (children : List Appeal) : Bool :=
  (ccstepsAppeal steps.first steps.rest children).sourceGuard ctx

/-- The same ordered guard at a boundary that supplies only child claims. -/
def Batch.claimGuard (steps : Batch) (ctx : Context) (children : List Formula) : Bool :=
  steps.goal.syntaxOk && steps.first.guard ctx && steps.rest.all (CcStep.guard · ctx) &&
    compatibleFrom steps.first.originalGoal steps.rest && (children == steps.premises.ordered)

def Batch.build (steps : Batch) (ctx : Context) (children : List Appeal) : Option Appeal :=
  (ccstepsAppeal steps.first steps.rest children).candidate ctx

def Batch.rewriteFacts (steps : Batch) (ctx : Context) : Prop :=
  ∀ step ∈ steps.first :: steps.rest, step.rewriteFacts ctx

end Silmaril.Milawa.OrderedRewrite
