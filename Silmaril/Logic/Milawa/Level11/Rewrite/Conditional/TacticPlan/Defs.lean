module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Defs
public import Silmaril.Logic.Milawa.Level10.Live.Fast.Defs

/-! The typed projection of RW.MAKE-CREWRITE-CLAUSE-PLAN. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Rewrite.Conditional.TacticPlan

open ClauseRewrite.Live (StepRecord)
open OrderedRewrite (Batch)

def seed (original : Clause) (theory : String) : Level10.Live.Plan :=
  ⟨⟨original, [], theory, []⟩, none⟩

/-- Use the common typed summary. Its FAST recurrence is proved to
project the same live sweep. The SLOW slot keeps the reverse record. -/
def project (original : Clause) (theory : String) (fast : Bool) (batch : Batch) : Option Level10.Live.Plan := do
  let steps := batch.first :: batch.rest
  let summary := Level10.Live.Fast.Summary.ofSteps [] steps
  let record ← if fast then some none else some <$> steps.mapM StepRecord.ofStep
  return ⟨⟨original, summary.prime, theory, Silmaril.Milawa.keepLast summary.forced⟩, record⟩

/-- Only the progress comparison reverses the prime. The stored prime and
the child residual stay in reverse processing order. -/
def classify (plan : Level10.Live.Plan) : Plan :=
  if plan.fields.prime.reverse == plan.fields.original then .failed plan.fields.original
  else .live plan

/-- Conservative exclusions for the pinned lower producer. Check the
selected theory even for candidates that fail and leave no trace. -/
def inScope (worlds : List World) (index : Nat) (theory : String) (original : Clause) : Bool :=
  let noAddition := fun term : Term => term.wellFormed (fun name _ => name != "+") (fun _ => true)
  (World.find index worlds).any fun world =>
    let selected := world.theory theory
    (!(world.forcingp && world.blimit != 0) ||
      selected.allRules (fun rule => rule.hyps.all (fun hyp => !hyp.limitp || hyp.forceMode == .never))) &&
    (world.depth == 0 ||
      (original.all noAddition && world.defs.all (fun defn => noAddition defn.body) &&
        selected.allRules (fun rule => noAddition rule.lhs && noAddition rule.rhs &&
          rule.hyps.all (fun hyp => noAddition hyp.term))))

/-- An unsupported sweep or uncertifiable record yields NONE. A genuine
no-progress observation yields the source's FAIL plan. -/
def make (ctx : Context) (worlds : List World) (index : Nat) (theory : String)
    (fast : Bool) (original : Clause) : Option Plan := do
  if !inScope worlds index theory original then none else
  let live := Level9.Mixed.worldContext ctx worlds index
  let batch ← Level10.Live.compute live worlds index (seed original theory)
  let plan ← project original theory fast batch
  if (Plan.live plan).sourceOk live worlds index then
    some (classify plan)
  else none

/-- The source child roots of a progressing waterstep. -/
def children (plan : Level10.Live.Plan) : Goals :=
  (Plan.live plan).view.prime.toList ++ forcedClauses plan.fields.forced

end Silmaril.Milawa.Level11.Rewrite.Conditional.TacticPlan
