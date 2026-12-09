module

public import Silmaril.Logic.Milawa.Level11.Envelope.Defs
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
import Silmaril.Proofs.Logic.Milawa.Level11.Envelope.Context

public section

namespace Silmaril.Milawa.Level11.Envelope.Proofs

universe u s

theorem proofpIff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : proofp checks ctx input = true ↔ SourceGuard checks ctx input := by
  cases input with
  | mk tag claim children extras =>
    cases extras <;> simp [proofp, SourceGuard, Bool.and_eq_true, and_assoc, staticChecksIff]

theorem proofpLevel10Iff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) :
    proofp checks ctx input = true ↔ input.method = "LEVEL11.PROOFP" ∧ ContextDelta ctx ∧
      Level10.Wrapper.proofp checks ctx { input with method := "LEVEL10.PROOFP" } = true := by
  rw [proofpIff, Level10.Wrapper.proofp_iff]
  constructor
  · rintro ⟨tag, children, extras, decoded, ⟨ready, defs, worlds⟩, shape, claim, core⟩
    exact ⟨tag, toDelta ready, rfl, children, extras, decoded,
      ⟨toLevel10 ready, defs, worlds⟩, shape, claim, core⟩
  · rintro ⟨tag, delta, _, children, extras, decoded, ⟨ready, defs, worlds⟩, shape, claim, core⟩
    exact ⟨tag, children, extras, decoded, ⟨ofLevel10 ready delta, defs, worlds⟩, shape, claim, core⟩

theorem rowCheckIff (ctx : Context) (row : EnvironmentRow) :
    row.check ctx = true ↔ row.Facts ctx := by
  cases row <;> simp [EnvironmentRow.check, EnvironmentRow.Facts, List.all_eq_true,
    Bool.and_eq_true, and_assoc]

theorem envOkIff {Tactic : Type s} (envRow : Tactic → Option EnvironmentRow) (ctx : Context)
    (trace : Trace Tactic) : trace.envOk envRow ctx = true ↔ trace.EnvironmentOk envRow ctx := by
  induction trace with
  | original goals => simp [Trace.envOk, Trace.EnvironmentOk]
  | step goals tactic history ih =>
    cases h : envRow tactic <;>
      simp [Trace.envOk, Trace.EnvironmentOk, h, Bool.and_eq_true, ih, rowCheckIff]

theorem skeletonOkIff {Tactic : Type s} (checks : TacticChecks Tactic) (ctx : Context)
    (worlds : List World) (trace : Trace Tactic) (claim : Formula) (children : List Formula) :
    skeletonOk checks ctx worlds trace claim children = true ↔
      SkeletonGuard checks ctx worlds trace claim children := by
  cases original : goalFormulas trace.originalGoals <;>
    simp [skeletonOk, SkeletonGuard, original, Bool.and_eq_true, and_assoc]

end Silmaril.Milawa.Level11.Envelope.Proofs
