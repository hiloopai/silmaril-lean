module

public import Silmaril.Logic.Milawa.Level11.Envelope.Defs
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Envelope.Context
import Silmaril.Proofs.Logic.Milawa.Level11.Envelope.Checker

public section

namespace Silmaril.Milawa.Level11.Envelope

open Silmaril.Milawa.ClauseRules

universe u v w p s

theorem checkContext_iff (ctx : Context) : checkContext ctx = true ↔ SourceContext ctx :=
  Proofs.checkContextIff ctx

theorem SourceContext.toLevel10 {ctx : Context} (ready : SourceContext ctx) :
    Level10.Wrapper.SourceContext ctx :=
  Proofs.toLevel10 ready

theorem checkContext_iff_level10 (ctx : Context) : checkContext ctx = true ↔
    Level10.Wrapper.checkContext ctx = true ∧ ContextDelta ctx :=
  Proofs.checkContextIffLevel10 ctx

theorem staticChecks_iff (ctx : Context) (defs : List Definition) (worlds : List World) :
    staticChecks ctx defs worlds = true ↔
      SourceContext ctx ∧ DefinitionsOk ctx defs ∧ WorldsOk ctx worlds :=
  Proofs.staticChecksIff ctx defs worlds

theorem proofp_iff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : proofp checks ctx input = true ↔ SourceGuard checks ctx input :=
  Proofs.proofpIff checks ctx input

/-- The same auxiliary check permits exact projection after changing the outer
tag. The Level 11-only context requirements are explicit in the converse. -/
theorem proofp_level10_iff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) :
    proofp checks ctx input = true ↔ input.method = "LEVEL11.PROOFP" ∧ ContextDelta ctx ∧
      Level10.Wrapper.proofp checks ctx { input with method := "LEVEL10.PROOFP" } = true :=
  Proofs.proofpLevel10Iff checks ctx input

theorem EnvironmentRow.check_iff (ctx : Context) (row : EnvironmentRow) :
    row.check ctx = true ↔ row.Facts ctx :=
  Proofs.rowCheckIff ctx row

theorem Trace.envOk_iff {Tactic : Type s} (envRow : Tactic → Option EnvironmentRow) (ctx : Context)
    (trace : Trace Tactic) : trace.envOk envRow ctx = true ↔ trace.EnvironmentOk envRow ctx :=
  Proofs.envOkIff envRow ctx trace

theorem skeletonOk_iff {Tactic : Type s} (checks : TacticChecks Tactic) (ctx : Context)
    (worlds : List World) (trace : Trace Tactic) (claim : Formula) (children : List Formula) :
    skeletonOk checks ctx worlds trace claim children = true ↔
      SkeletonGuard checks ctx worlds trace claim children :=
  Proofs.skeletonOkIff checks ctx worlds trace claim children

theorem step_skeleton_iff {Prior : Type u} {Rewrite : Type v} {Ccsteps : Type w}
    {Plan : Type p} {Tactic : Type s}
    (prior : Level6.PriorStep Prior) (level8 : Level8.Wrapper.LocalChecks Rewrite Ccsteps)
    (level9 : Level9.Wrapper.LocalGuard) (level10 : Level10.Wrapper.LocalGuard Plan)
    (checks : TacticChecks Tactic) (ctx : Context) (worlds : List World) (defs : List Definition)
    (trace : Trace Tactic) (claim : Formula) (children : List Formula) :
    step prior level8 level9 level10 checks ctx worlds defs localMethod claim children
      (.skeleton trace) = true ↔ SkeletonGuard checks ctx worlds trace claim children :=
  skeletonOk_iff checks ctx worlds trace claim children

theorem step_inherited {Prior : Type u} {Rewrite : Type v} {Ccsteps : Type w}
    {Plan : Type p} {Tactic : Type s}
    (prior : Level6.PriorStep Prior) (level8 : Level8.Wrapper.LocalChecks Rewrite Ccsteps)
    (level9 : Level9.Wrapper.LocalGuard) (level10 : Level10.Wrapper.LocalGuard Plan)
    (checks : TacticChecks Tactic) {ctx : Context} {worlds : List World} {defs : List Definition}
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : Level10.Wrapper.StepExtras Prior Rewrite Ccsteps Plan}
    (fallback : method ≠ localMethod) :
    step prior level8 level9 level10 checks ctx worlds defs method claim children (.inherited extras) =
      Level10.Wrapper.step prior level8 level9 level10 ctx worlds defs method claim children extras := by
  simp [step, fallback]

/-- Inherited derivability uses the Level 10 contracts and the actual context
projection. It requires no skeleton compiler soundness premise. -/
theorem step_inherited_derives {Prior : Type u} {Rewrite : Type v} {Ccsteps : Type w}
    {Plan : Type p} {Tactic : Type s}
    {prior : Level6.PriorStep Prior} {level8 : Level8.Wrapper.LocalChecks Rewrite Ccsteps}
    {level9 : Level9.Wrapper.LocalGuard} {level10 : Level10.Wrapper.LocalGuard Plan}
    {checks : TacticChecks Tactic} (priorSound : prior.Sound)
    (traceSound : level8.compileTrace.Sound) (ccstepSound : level8.ccstepList.Sound)
    (level9Sound : Level9.Wrapper.WorldGuard.Sound level9)
    (level10Sound : Level9.Wrapper.WorldGuard.Sound level10)
    {ctx : Context} {worlds : List World} {defs : List Definition} (ready : SourceContext ctx)
    (defsOk : DefinitionsOk ctx defs) (worldsReady : WorldsOk ctx worlds)
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : Level10.Wrapper.StepExtras Prior Rewrite Ccsteps Plan}
    (fallback : method ≠ localMethod)
    (accepted : step prior level8 level9 level10 checks ctx worlds defs method claim children
      (.inherited extras) = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Level10.Wrapper.step_derives priorSound traceSound ccstepSound level9Sound level10Sound
    ready.toLevel10 defsOk worldsReady
    (step_inherited prior level8 level9 level10 checks fallback ▸ accepted) proved

end Silmaril.Milawa.Level11.Envelope
