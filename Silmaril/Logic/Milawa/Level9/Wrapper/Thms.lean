module

public import Silmaril.Logic.Milawa.Level9.Wrapper.Defs
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Proofs.Logic.Milawa.Level9.Wrapper

public section

namespace Silmaril.Milawa.Level9.Wrapper

open Silmaril.Milawa.ClauseRules

universe u v w

theorem SourceContext.toLevel8 {ctx : Context} (ready : SourceContext ctx) :
    Level8.Wrapper.SourceContext ctx := ready

theorem checkContext_iff (ctx : Context) : checkContext ctx = true ↔ SourceContext ctx :=
  Level8.Wrapper.checkContext_iff ctx

theorem worldsOk_iff (ctx : Context) (worlds : List World) :
    worldsOk ctx worlds = true ↔ WorldsOk ctx worlds :=
  Proofs.worldsOkIff ctx worlds

theorem staticChecks_iff (ctx : Context) (defs : List Definition) (worlds : List World) :
    staticChecks ctx defs worlds = true ↔
      SourceContext ctx ∧ DefinitionsOk ctx defs ∧ WorldsOk ctx worlds :=
  Proofs.staticChecksIff ctx defs worlds

theorem proofpWithMethod_iff {Core : Type u} (method : String) (checks : CoreChecks Core)
    (ctx : Context) (input : Appeal Core) :
    proofpWithMethod method checks ctx input = true ↔ SourceGuardWithMethod method checks ctx input :=
  Proofs.proofpWithMethodIff method checks ctx input

theorem proofp_iff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : proofp checks ctx input = true ↔ SourceGuard checks ctx input :=
  proofpWithMethod_iff _ checks ctx input

theorem proofp_level8_iff {Core : Type u} (checks : Level8.Wrapper.CoreChecks Core)
    (ctx : Context) (input : Appeal Core) :
    proofp (CoreChecks.level8 checks) ctx input = true ↔
      input.method = "LEVEL9.PROOFP" ∧ input.children = [] ∧
      ∃ e, input.extras = some e ∧ WorldsOk ctx e.worlds ∧
        Level8.Wrapper.proofp checks ctx ⟨"LEVEL8.PROOFP", input.claim, [], some (e.defs, e.core)⟩ =
          true :=
  Proofs.proofpLevel8Iff checks ctx input

theorem step_inherited {Prior : Type u} {Trace : Type v} {Ccsteps : Type w}
    (prior : Level6.PriorStep Prior) (level8 : Level8.Wrapper.LocalChecks Trace Ccsteps)
    (localCheck : LocalGuard) {ctx : Context} {worlds : List World} {defs : List Definition}
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : Level8.Wrapper.StepExtras Prior Trace Ccsteps} (fallback : method ≠ localMethod) :
    step prior level8 localCheck ctx worlds defs method claim children (.inherited extras) =
      Level8.Wrapper.step prior level8 ctx defs method claim children extras := by
  simp [step, fallback]

theorem step_inherited_derives {Prior : Type u} {Trace : Type v} {Ccsteps : Type w}
    {prior : Level6.PriorStep Prior} {level8 : Level8.Wrapper.LocalChecks Trace Ccsteps}
    {localCheck : LocalGuard} (priorSound : prior.Sound) (traceSound : level8.compileTrace.Sound)
    (ccstepSound : level8.ccstepList.Sound) {ctx : Context} {worlds : List World}
    {defs : List Definition} (ready : SourceContext ctx) (defsOk : DefinitionsOk ctx defs)
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : Level8.Wrapper.StepExtras Prior Trace Ccsteps} (fallback : method ≠ localMethod)
    (accepted : step prior level8 localCheck ctx worlds defs method claim children
      (.inherited extras) = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Level8.Wrapper.step_derives priorSound traceSound ccstepSound ready defsOk
    (step_inherited prior level8 localCheck fallback ▸ accepted) proved

/-- The global world gate is a premise of local soundness. It is not a
repeated check in the single-node dispatcher. -/
theorem step_derives {Prior : Type u} {Trace : Type v} {Ccsteps : Type w}
    {prior : Level6.PriorStep Prior} {level8 : Level8.Wrapper.LocalChecks Trace Ccsteps}
    {localCheck : LocalGuard} (priorSound : prior.Sound)
    (traceSound : level8.compileTrace.Sound) (ccstepSound : level8.ccstepList.Sound)
    (localSound : WorldGuard.Sound localCheck) {ctx : Context} {worlds : List World}
    {defs : List Definition} (ready : SourceContext ctx) (defsOk : DefinitionsOk ctx defs)
    (worldsReady : WorldsOk ctx worlds) {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : StepExtras Prior Trace Ccsteps}
    (accepted : step prior level8 localCheck ctx worlds defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.stepDerives priorSound traceSound ccstepSound localSound ready defsOk worldsReady
    accepted proved

end Silmaril.Milawa.Level9.Wrapper
