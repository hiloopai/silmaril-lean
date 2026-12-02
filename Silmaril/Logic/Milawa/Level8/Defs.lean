module

public import Silmaril.Logic.Milawa.RulePremises.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8
universe u v w

variable {Term : Type u} {Formula : Type v}

/-- The order used by the source trace collector when both inputs are nonempty. -/
def mergeForced (left right : List Formula) : List Formula :=
  match left, right with
  | [], _ => right
  | _, [] => left
  | f :: fs, _ => fs.reverse ++ f :: right

/-- The fragment of a trace read by the forced-goal collector. A force node
contributes its own whole formula. Other nodes only contribute their subtraces. -/
inductive TraceGoals (Formula : Type v) where
  | force (formula : Formula)
  | step (subtraces : List (TraceGoals Formula))

mutual
  def TraceGoals.collect : TraceGoals Formula → List Formula
    | .force formula => [formula]
    | .step subtraces => TraceGoals.collectList subtraces

  def TraceGoals.collectList : List (TraceGoals Formula) → List Formula
    | [] => []
    | t :: ts => mergeForced t.collect (TraceGoals.collectList ts)
end

/-- The conclusion and child protocol of `RW.COMPILE-TRACE`. The trace formula
and the collector projection come from the trace decoder and validator. -/
def compileTracePremises [DecidableEq Formula] (trace : TraceGoals Formula) : List Formula :=
  keepLast trace.collect

def matchesCompileTraceAppeal [DecidableEq Formula] (traceFormula : Formula)
    (trace : TraceGoals Formula) (conclusion : Formula) (children : List Formula) : Bool :=
  decide (conclusion = traceFormula ∧ children = compileTracePremises trace)

/-- The two syntax operations used by the ccstep goal projections. For Milawa,
a literal is the assertion that the term differs from NIL. -/
structure ClauseSyntax (Term : Type u) (Formula : Type v) where
  literal : Term → Formula
  por : Formula → Formula → Formula

def ClauseSyntax.clause (clauses : ClauseSyntax Term Formula) (head : Term) :
    List Term → Formula
  | [] => clauses.literal head
  | next :: rest => clauses.por (clauses.literal head) (clauses.clause next rest)

/-- Projection of the contradiction or IFF-trace fields of a ccstep.
The obvious flag records the source's `CLAUSE.OBVIOUS-TERMP` on the RHS. -/
inductive CcStepResult (Term : Type u) (Formula : Type v) where
  | contradiction
  | rewrite (rhs : Term) (obvious : Bool) (trace : TraceGoals Formula)

/-- The fields used by the structural ccstep-list check, after projecting the
left and right negative hypotheses from the hypbox. -/
structure CcStep (Term : Type u) (Formula : Type v) where
  term : Term
  left : List Term
  right : List Term
  result : CcStepResult Term Formula

def CcStep.originalGoal (clauses : ClauseSyntax Term Formula) (step : CcStep Term Formula) :
    Formula :=
  let todo := clauses.clause step.term step.left
  match step.right with
  | [] => todo
  | r :: rs => clauses.por todo (clauses.clause r rs)

/-- The clause-prime fields of a ccstep. For the terminal step this is the
fully rewritten clause, or `none` if the step proved it. -/
def CcStep.clausePrime (step : CcStep Term Formula) : Option (Term × List Term) :=
  match step.result with
  | .contradiction | .rewrite _ true _ => none
  | .rewrite rhs false _ => some (rhs, step.right)

/-- A non-proved step requires this exact result goal, with the rewritten
literal pushed onto the done list. -/
def CcStep.residualGoal (clauses : ClauseSyntax Term Formula) (step : CcStep Term Formula) :
    Option Formula :=
  step.clausePrime.map fun (rhs, rest) =>
    let done := clauses.clause rhs rest
    match step.left with
    | [] => done
    | l :: ls => clauses.por (clauses.clause l ls) done

def CcStep.forcedGoals (step : CcStep Term Formula) : List Formula :=
  match step.result with
  | .contradiction => []
  | .rewrite _ _ trace => trace.collect

/-- A source ccstep list is nonempty and puts the terminal rewrite step first. -/
structure CcSteps (Term : Type u) (Formula : Type v) where
  first : CcStep Term Formula
  rest : List (CcStep Term Formula)

def CcSteps.originalGoal (clauses : ClauseSyntax Term Formula) (steps : CcSteps Term Formula) :
    Formula :=
  (steps.rest.getLast?.getD steps.first).originalGoal clauses

/-- Each edge supplies the next step's exact residual goal. A proved step
can enter the chain as its first step. -/
inductive CompatibleFrom (clauses : ClauseSyntax Term Formula) :
    Formula → List (CcStep Term Formula) → Prop
  | nil (goal : Formula) : CompatibleFrom clauses goal []
  | cons {goal : Formula} {step : CcStep Term Formula} {rest : List (CcStep Term Formula)} :
      step.residualGoal clauses = some goal →
      CompatibleFrom clauses (step.originalGoal clauses) rest →
      CompatibleFrom clauses goal (step :: rest)

/-- Walk in builder order. Each following step needs the preceding step's
original goal and must have a residual, even if the first step was proved. -/
def compatibleFrom [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (proved : Formula) : List (CcStep Term Formula) → Bool
  | [] => true
  | step :: rest =>
    decide (step.residualGoal clauses = some proved) &&
      compatibleFrom clauses (step.originalGoal clauses) rest

def CcSteps.forcedGoals (steps : CcSteps Term Formula) : List Formula :=
  steps.first.forcedGoals ++ steps.rest.flatMap CcStep.forcedGoals

def CcSteps.premises [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (steps : CcSteps Term Formula) : RulePremises Formula :=
  ⟨steps.first.residualGoal clauses, keepLast steps.forcedGoals⟩

/-- The compatibility, conclusion and ordered child part of
`RW.CCSTEP-LIST-BLDR-OKP`. The source also validates the ccstep and trace
objects and checks arities and the rewrite environment. -/
def CcSteps.matchesAppeal [DecidableEq Formula] (clauses : ClauseSyntax Term Formula)
    (steps : CcSteps Term Formula) (conclusion : Formula) (children : List Formula) : Bool :=
  compatibleFrom clauses (steps.first.originalGoal clauses) steps.rest &&
    decide (conclusion = steps.originalGoal clauses ∧ children = (steps.premises clauses).ordered)

/-- A compatible list whose first residual is its final original goal
already has an input proof of the latter. -/
def CcSteps.reuseResidual [DecidableEq Formula] {Proof : Formula → Type w}
    (clauses : ClauseSyntax Term Formula) (steps : CcSteps Term Formula)
    (proofs : ProofList Proof (steps.premises clauses).ordered) :
    Option (Proof (steps.originalGoal clauses)) :=
  if compatibleFrom clauses (steps.first.originalGoal clauses) steps.rest then
    (steps.premises clauses).reuseResidual (steps.originalGoal clauses) proofs
  else none

def CcSteps.restoreForced [DecidableEq Formula] {Proof : Formula → Type w}
    (clauses : ClauseSyntax Term Formula) (steps : CcSteps Term Formula)
    (proofs : ProofList Proof (steps.premises clauses).ordered) :
    Option (ProofList Proof steps.forcedGoals) :=
  ((steps.premises clauses).forcedProofs proofs).select steps.forcedGoals

def restoreTraceForced [DecidableEq Formula] {Proof : Formula → Type w}
    (trace : TraceGoals Formula) (proofs : ProofList Proof (compileTracePremises trace)) :
    Option (ProofList Proof trace.collect) :=
  proofs.select trace.collect

end Silmaril.Milawa.Level8
