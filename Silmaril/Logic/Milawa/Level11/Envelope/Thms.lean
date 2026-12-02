module

public import Silmaril.Logic.Milawa.Level11.Envelope.Defs
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Envelope.Context
import Silmaril.Proofs.Logic.Milawa.Level11.Envelope.Checker

public section

namespace Silmaril.Milawa.Level11.Envelope

universe u s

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

end Silmaril.Milawa.Level11.Envelope
