module

public import Silmaril.Logic.Milawa.Level10.Wrapper.Defs
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms
import Silmaril.Proofs.Logic.Milawa.Level10.Wrapper

public section

namespace Silmaril.Milawa.Level10.Wrapper

open Silmaril.Milawa.ClauseRules

universe u v w p

theorem SourceContext.toLevel9 {ctx : Context} (ready : SourceContext ctx) :
    Level9.Wrapper.SourceContext ctx := ready

theorem checkContext_iff (ctx : Context) : checkContext ctx = true ↔ SourceContext ctx :=
  Level9.Wrapper.checkContext_iff ctx

theorem staticChecks_iff (ctx : Context) (defs : List Definition) (worlds : List World) :
    staticChecks ctx defs worlds = true ↔
      SourceContext ctx ∧ Level9.Wrapper.DefinitionsOk ctx defs ∧ Level9.Wrapper.WorldsOk ctx worlds :=
  Level9.Wrapper.staticChecks_iff ctx defs worlds

theorem proofp_iff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : proofp checks ctx input = true ↔ SourceGuard checks ctx input :=
  Level9.Wrapper.proofpWithMethod_iff _ checks ctx input

/-- When the same auxiliary checker is used, the two envelopes differ only
in the outer method tag. -/
theorem proofp_level9_iff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) :
    proofp checks ctx input = true ↔ input.method = "LEVEL10.PROOFP" ∧
      Level9.Wrapper.proofp checks ctx { input with method := "LEVEL9.PROOFP" } = true :=
  Proofs.proofpLevel9Iff checks ctx input

theorem step_inherited {Prior : Type u} {Trace : Type v} {Ccsteps : Type w} {Plan : Type p}
    (prior : Level6.PriorStep Prior) (level8 : Level8.Wrapper.LocalChecks Trace Ccsteps)
    (level9 : Level9.Wrapper.LocalGuard) (localCheck : LocalGuard Plan)
    {ctx : Context} {worlds : List World} {defs : List Definition} {method : Level1.Method}
    {claim : Formula} {children : List Formula}
    {extras : Level9.Wrapper.StepExtras Prior Trace Ccsteps} (fallback : method ≠ localMethod) :
    step prior level8 level9 localCheck ctx worlds defs method claim children (.inherited extras) =
      Level9.Wrapper.step prior level8 level9 ctx worlds defs method claim children extras := by
  simp [step, fallback]

theorem step_inherited_derives {Prior : Type u} {Trace : Type v} {Ccsteps : Type w} {Plan : Type p}
    {prior : Level6.PriorStep Prior} {level8 : Level8.Wrapper.LocalChecks Trace Ccsteps}
    {level9 : Level9.Wrapper.LocalGuard} {localCheck : LocalGuard Plan}
    (priorSound : prior.Sound) (traceSound : level8.compileTrace.Sound)
    (ccstepSound : level8.ccstepList.Sound) (level9Sound : Level9.Wrapper.WorldGuard.Sound level9)
    {ctx : Context} {worlds : List World} {defs : List Definition} (ready : SourceContext ctx)
    (defsOk : Level9.Wrapper.DefinitionsOk ctx defs) (worldsReady : Level9.Wrapper.WorldsOk ctx worlds)
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : Level9.Wrapper.StepExtras Prior Trace Ccsteps} (fallback : method ≠ localMethod)
    (accepted : step prior level8 level9 localCheck ctx worlds defs method claim children
      (.inherited extras) = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Level9.Wrapper.step_derives priorSound traceSound ccstepSound level9Sound ready defsOk worldsReady
    (step_inherited prior level8 level9 localCheck fallback ▸ accepted) proved

theorem step_derives {Prior : Type u} {Trace : Type v} {Ccsteps : Type w} {Plan : Type p}
    {prior : Level6.PriorStep Prior} {level8 : Level8.Wrapper.LocalChecks Trace Ccsteps}
    {level9 : Level9.Wrapper.LocalGuard} {localCheck : LocalGuard Plan}
    (priorSound : prior.Sound) (traceSound : level8.compileTrace.Sound)
    (ccstepSound : level8.ccstepList.Sound) (level9Sound : Level9.Wrapper.WorldGuard.Sound level9)
    (localSound : Level9.Wrapper.WorldGuard.Sound localCheck) {ctx : Context}
    {worlds : List World} {defs : List Definition} (ready : SourceContext ctx)
    (defsOk : Level9.Wrapper.DefinitionsOk ctx defs) (worldsReady : Level9.Wrapper.WorldsOk ctx worlds)
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : StepExtras Prior Trace Ccsteps Plan}
    (accepted : step prior level8 level9 localCheck ctx worlds defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.stepDerives priorSound traceSound ccstepSound level9Sound localSound ready defsOk worldsReady
    accepted proved

end Silmaril.Milawa.Level10.Wrapper
