module

public import Silmaril.Logic.Milawa.Level10.Live.Fast.Defs
import Silmaril.Proofs.Logic.Milawa.Level10.Live.Fast

public section

namespace Silmaril.Milawa.Level10.Live.Fast

open ClauseRewrite.Live (Control)
open OrderedRewrite (Batch)

/-- The fast recurrence projects the actual live sweep, including failure,
the proved flag, the reversed prime and all forced occurrences. -/
theorem sweep_projection (ctrl : Control) (todo done : List Term) :
    Fast.sweep ctrl todo done [] =
      (Live.sweep ctrl todo done []).map (Summary.ofSteps done) :=
  Proofs.sweepProjection ctrl todo done

theorem summary_of_compute {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {batch : Batch} (computed : compute ctx worlds index plan = some batch) :
    ∃ world, World.resolve ctx index worlds = some world ∧
      Fast.sweep (Control.fromWorld ctx world plan.fields.theoryName) plan.fields.original [] [] =
        some (Summary.ofSteps [] (batch.first :: batch.rest)) :=
  Proofs.fromCompute computed

/-- The live sweep supplies the schedule, goal, residual association and
compatibility chain without additional checker premises. -/
theorem structure_of_compute {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {batch : Batch} (computed : compute ctx worlds index plan = some batch) :
    Typed.sweepOk plan.fields.original [] (batch.first :: batch.rest).reverse = true ∧
      Level8.clause plan.fields.original = some batch.goal ∧
      Level8.clause (Typed.prime batch.first) = batch.premises.residual ∧
      batch.goal.syntaxOk = true ∧
      Level8.compatibleFrom batch.first.originalGoal batch.rest = true :=
  Proofs.structureOfCompute computed

/-- On decoded FAST plans the concrete acceptance is exactly the source
field comparison against the live fast summary, with a nonempty computed
record certifiable by the current typed trace checker. -/
theorem claimsGuard_iff (ctx : Context) (worlds : List World) (index : Nat)
    (fields : PlanFields) (goal : Formula) (claims : List Formula) :
    Live.claimsGuard ctx worlds index ⟨fields, none⟩ goal claims = true ↔
      fields.original.all (Level8.termAtbl ctx) = true ∧
      ∃ world batch summary, World.resolve ctx index worlds = some world ∧
        Live.sweep (Control.fromWorld ctx world fields.theoryName) fields.original [] [] =
          some (batch.first :: batch.rest) ∧ CompilerChecks ctx batch ∧
        Fast.sweep (Control.fromWorld ctx world fields.theoryName) fields.original [] [] = some summary ∧
        Matches fields summary goal claims :=
  Proofs.claimsGuardIff ctx worlds index fields goal claims

end Silmaril.Milawa.Level10.Live.Fast
