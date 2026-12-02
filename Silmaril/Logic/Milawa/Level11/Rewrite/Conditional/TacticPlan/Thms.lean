module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.TacticPlan.Defs
import Silmaril.Proofs.Logic.Milawa.Level11.TacticPlan

public section

namespace Silmaril.Milawa.Level11.Rewrite.Conditional.TacticPlan

open ClauseRewrite.Live (StepRecord)
open OrderedRewrite (Batch)

theorem project_spec {original : Clause} {theory : String} {fast : Bool} {batch : Batch}
    {plan : Level10.Live.Plan} (projected : project original theory fast batch = some plan) :
    let steps := batch.first :: batch.rest
    let summary := Level10.Live.Fast.Summary.ofSteps [] steps
    plan.fields = ⟨original, summary.prime, theory, Silmaril.Milawa.keepLast summary.forced⟩ ∧
      (if fast then plan.record = none
       else ∃ record, steps.mapM StepRecord.ofStep = some record ∧ plan.record = some record) :=
  Proofs.project_spec projected

theorem make_spec {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {fast : Bool} {original : Clause} {out : Plan} :
    make ctx worlds index theory fast original = some out ↔
      let live := Level9.Mixed.worldContext ctx worlds index
      inScope worlds index theory original = true ∧
      ∃ batch plan, Level10.Live.compute live worlds index (seed original theory) = some batch ∧
        project original theory fast batch = some plan ∧
        (Plan.live plan).sourceOk live worlds index = true ∧ classify plan = out :=
  Proofs.make_spec

/-- A returned FAIL identifies the exact checked unchanged forward clause. -/
theorem failed_spec {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {fast : Bool} {original failed : Clause}
    (made : make ctx worlds index theory fast original = some (.failed failed)) :
    let live := Level9.Mixed.worldContext ctx worlds index
    ∃ batch plan, Level10.Live.compute live worlds index (seed original theory) = some batch ∧
      project original theory fast batch = some plan ∧
      (Plan.live plan).sourceOk live worlds index = true ∧
      plan.fields.prime.reverse = original ∧ failed = original :=
  Proofs.failed_spec made

theorem progressed_spec {ctx : Context} {worlds : List World} {index : Nat} {theory : String}
    {fast : Bool} {original : Clause} {plan : Level10.Live.Plan}
    (made : make ctx worlds index theory fast original = some (.live plan)) :
    plan.fields.original = original ∧ plan.fields.theoryName = theory ∧
      plan.fields.prime.reverse ≠ original ∧
      (Plan.live plan).sourceOk (Level9.Mixed.worldContext ctx worlds index) worlds index = true :=
  Proofs.progressed_spec made

end Silmaril.Milawa.Level11.Rewrite.Conditional.TacticPlan
