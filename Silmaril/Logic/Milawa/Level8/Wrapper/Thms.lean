module

public import Silmaril.Logic.Milawa.Level8.Wrapper.Defs
import Silmaril.Proofs.Logic.Milawa.Level8.Wrapper

public section

namespace Silmaril.Milawa.Level8.Wrapper

open Silmaril.Milawa.ClauseRules

universe u v w

theorem SourceContext.toLevel7 {ctx : Context} (ready : SourceContext ctx) :
    Level7.SourceContext ctx :=
  Proofs.toLevel7 ready

theorem checkContext_iff (ctx : Context) : checkContext ctx = true ↔ SourceContext ctx :=
  Proofs.checkContextIff ctx

theorem checkContext_toLevel7 {ctx : Context} (checked : checkContext ctx = true) :
    Level7.checkContext ctx = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1

theorem checkDefinitions_iff (ctx : Context) (defs : List Definition) :
    checkDefinitions ctx defs = true ↔ DefinitionsOk ctx defs :=
  Proofs.checkDefinitionsIff ctx defs

theorem proofp_iff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : proofp checks ctx input = true ↔ SourceGuard checks ctx input :=
  Proofs.proofpIff checks ctx input

theorem proofp_context_toLevel7 {Core : Type u} {checks : CoreChecks Core}
    {ctx : Context} {input : Appeal Core} (accepted : proofp checks ctx input = true) :
    Level7.checkContext ctx = true :=
  Proofs.proofpContextToLevel7 accepted

/-- A wrapper specialized to inherited cores projects checking of that
same core and claim to the concrete typed Level 7 wrapper. -/
theorem proofp_level7 {Prior : Type u} {prior : Level6.PriorStep Prior}
    {ctx : Context} {input : Appeal (Level7.Appeal Prior)}
    (accepted : proofp (CoreChecks.level7 prior) ctx input = true) :
    ∃ defs core, input.extras = some (defs, core) ∧
      (Level7.level prior).Accepts ctx core input.claim :=
  Proofs.proofpLevel7 accepted

/-- One-step composition with ordered child derivations. The two new
branches require their own local contracts. The inherited branch invokes
the concrete Level 7 theorem after the context projection. -/
theorem step_derives {Prior : Type u} {Trace : Type v} {Ccsteps : Type w}
    {prior : Level6.PriorStep Prior} {checks : LocalChecks Trace Ccsteps}
    (inherited : prior.Sound) (traceSound : checks.compileTrace.Sound)
    (ccstepSound : checks.ccstepList.Sound) {ctx : Context} {defs : List Definition}
    (ready : SourceContext ctx) (definitions : DefinitionsOk ctx defs)
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : StepExtras Prior Trace Ccsteps}
    (accepted : step prior checks ctx defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.stepDerives inherited traceSound ccstepSound ready definitions accepted proved

end Silmaril.Milawa.Level8.Wrapper
