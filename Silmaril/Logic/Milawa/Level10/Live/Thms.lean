module

public import Silmaril.Logic.Milawa.Level10.Live.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Thms
public import Silmaril.Logic.Milawa.Level8.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level8.Mixed.Defs
import Silmaril.Proofs.Logic.Milawa.Level10.Live

public section

namespace Silmaril.Milawa.Level10.Live

open OrderedRewrite (Batch)
open Level1 (Appeal)
open ClauseRewrite.Live (Control StepRecord)

theorem compute_spec {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {steps : Batch} (computed : compute ctx worlds index plan = some steps) :
    ∃ world, World.resolve ctx index worlds = some world ∧ World.valid ctx world = true ∧
      sweep (Control.fromWorld ctx world plan.fields.theoryName) plan.fields.original [] [] =
        some (steps.first :: steps.rest) ∧
      ∀ stored, plan.record = some stored → stored.map StepRecord.toStep = steps.first :: steps.rest :=
  Proofs.compute_spec computed

theorem record_of_guard {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula}
    (guard : claimsGuard ctx worlds index plan goal claims = true) :
    ∃ steps, compute ctx worlds index plan = some steps ∧ goal = steps.goal ∧
      Typed.recordClaimsGuard ctx plan.fields steps claims = true :=
  Proofs.record_of_guard guard

/-- Exact formula vector for the outer wrapper and Level 11 clausifier. -/
theorem ordered_of_guard {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula} (guard : claimsGuard ctx worlds index plan goal claims = true) :
    claims = orderedPremises plan.fields.prime plan.fields.forced :=
  Proofs.ordered_of_guard guard

theorem build_from_claims {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula} {steps : Batch}
    (computed : compute ctx worlds index plan = some steps)
    (guard : claimsGuard ctx worlds index plan goal claims = true)
    (arity : Level8.TraceArities ctx) (facts : BuildFacts ctx steps)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (children : List Appeal) (witness : Appeal),
      children.map Appeal.claim = claims ∧ build ctx worlds index plan goal children = some witness ∧
      Level1.level.Accepts ctx witness goal :=
  Proofs.build_from_claims computed guard arity facts proved

/-- The landed cumulative context supplies the computed batch's recipe facts. -/
theorem build_from_live_claims {ctx : Context} {worlds : List World} {index : Nat} {plan : Plan}
    {goal : Formula} {claims : List Formula} (live : Level8.Wrapper.SourceContext ctx)
    (guard : claimsGuard ctx worlds index plan goal claims = true)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ (children : List Appeal) (witness : Appeal),
      children.map Appeal.claim = claims ∧ build ctx worlds index plan goal children = some witness ∧
      Level1.level.Accepts ctx witness goal :=
  Proofs.build_from_live_claims live guard proved

/-- Build with the supplied checked appeals, using the live definitions
for evaluation and checking the result in the original context. -/
theorem build_from_checked {ctx : Context} {defs : List Definition} {worlds : List World}
    {index : Nat} {plan : Plan} {goal : Formula} {children : List Appeal}
    (ready : Level8.Wrapper.SourceContext ctx)
    (guard : claimsGuard (Level8.Mixed.localContext ctx defs) worlds index plan goal
      (children.map Appeal.claim) = true)
    (checked : Appeal.checkForest ctx children = true) :
    ∃ proof, build (Level8.Mixed.localContext ctx defs) worlds index plan goal children = some proof ∧
      Level1.level.Accepts ctx proof goal :=
  Proofs.build_from_checked ready guard checked

end Silmaril.Milawa.Level10.Live
