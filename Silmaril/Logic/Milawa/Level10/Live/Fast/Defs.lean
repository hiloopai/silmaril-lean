module

public import Silmaril.Logic.Milawa.Level10.Live.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10.Live.Fast

open ClauseRewrite.Live (Control)
open Level8 (CcStep Trace)
open OrderedRewrite (Batch)

/-- The typed three fields returned by RW.FAST-CREWRITE-CLAUSE. The forced
formulas retain their order and duplicates until the plan comparison. -/
structure Summary where
  proved : Bool
  prime : List Term
  forced : List Formula
  deriving DecidableEq, Repr

def Summary.ofSteps (done : List Term) : List CcStep → Summary
  | [] => ⟨false, done, []⟩
  | first :: rest => ⟨first.residualGoal.isNone, Typed.prime first,
      first.forcedGoals ++ rest.flatMap CcStep.forcedGoals⟩

/-- The source's fast clause recurrence over the live evidence producer.
Term computation is shared with the slow sweep. This fold retains the
RHS and forced formulas for each step and does not accumulate CCSteps. -/
def sweep (ctrl : Control) : List Term → List Term → List Formula → Option Summary
  | [], done, forces => some ⟨false, done, forces⟩
  | term :: todo, done, forces => do
    match ← takeEvidence ctrl term ⟨todo, done⟩ with
    | .contradiction _ => return ⟨true, [], forces⟩
    | .rewrite trace =>
      let rhs := trace.header.rhs
      let forces := trace.forced ++ forces
      if Level8.obvious rhs then return ⟨true, [], forces⟩
      else sweep ctrl todo (rhs :: done) forces

/-- The local trace checks needed to certify the computed record. The
schedule, formula shapes and compatibility chain follow from the sweep. -/
def CompilerChecks (ctx : Context) (batch : Batch) : Prop :=
  (batch.first :: batch.rest).all (CcStep.guard · ctx) = true

/-- The FAST plan fields and immediate child claims compared by the pinned
guard, once its selected rewrite result and typed shape have been supplied. -/
structure Matches (fields : PlanFields) (summary : Summary) (goal : Formula)
    (claims : List Formula) : Prop where
  prime : fields.prime = summary.prime
  forced : fields.forced = Silmaril.Milawa.keepLast summary.forced
  conclusion : Level8.clause fields.original = some goal
  children : claims = orderedPremises fields.prime fields.forced

end Silmaril.Milawa.Level10.Live.Fast
