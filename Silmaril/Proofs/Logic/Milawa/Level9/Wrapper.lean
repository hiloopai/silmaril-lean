module

public import Silmaril.Logic.Milawa.Level9.Wrapper.Defs
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms

public section

namespace Silmaril.Milawa.Level9.Wrapper.Proofs

open Silmaril.Milawa.ClauseRules

universe u v w

theorem worldsOkIff (ctx : Context) (worlds : List World) :
    worldsOk ctx worlds = true ↔ WorldsOk ctx worlds := by
  simp [worldsOk, WorldsOk, World.valid, List.all_eq_true, Bool.and_eq_true, and_assoc]

theorem staticChecksIff (ctx : Context) (defs : List Definition) (worlds : List World) :
    staticChecks ctx defs worlds = true ↔
      SourceContext ctx ∧ DefinitionsOk ctx defs ∧ WorldsOk ctx worlds := by
  simp [staticChecks, Bool.and_eq_true, and_assoc, Level8.Wrapper.checkContext_iff,
    Level8.Wrapper.checkDefinitions_iff, worldsOkIff]

theorem proofpWithMethodIff {Core : Type u} (method : String) (checks : CoreChecks Core)
    (ctx : Context) (input : Appeal Core) :
    proofpWithMethod method checks ctx input = true ↔ SourceGuardWithMethod method checks ctx input := by
  cases input with
  | mk tag claim children extras =>
    cases extras <;>
      simp [proofpWithMethod, SourceGuardWithMethod, Bool.and_eq_true, and_assoc, staticChecksIff]

theorem proofpLevel8Iff {Core : Type u} (checks : Level8.Wrapper.CoreChecks Core)
    (ctx : Context) (input : Appeal Core) :
    proofp (CoreChecks.level8 checks) ctx input = true ↔
      input.method = "LEVEL9.PROOFP" ∧ input.children = [] ∧
      ∃ e, input.extras = some e ∧ WorldsOk ctx e.worlds ∧
        Level8.Wrapper.proofp checks ctx ⟨"LEVEL8.PROOFP", input.claim, [], some (e.defs, e.core)⟩ =
          true := by
  rw [proofp, proofpWithMethodIff]
  constructor
  · rintro ⟨tag, children, e, extras, ⟨ready, defs, worlds⟩, shape, claim, core⟩
    exact ⟨tag, children, e, extras, worlds, (Level8.Wrapper.proofp_iff _ _ _).2
      ⟨rfl, rfl, e.defs, e.core, rfl, ready, defs, shape, claim, core⟩⟩
  · rintro ⟨tag, children, e, extras, worlds, accepted⟩
    obtain ⟨_, _, defs, core, decoded, ready, defsOk, shape, claim, checked⟩ :=
      (Level8.Wrapper.proofp_iff _ _ _).1 accepted
    cases Option.some.inj decoded
    exact ⟨tag, children, e, extras, ⟨ready, defsOk, worlds⟩, shape, claim, checked⟩

theorem stepDerives {Prior : Type u} {Trace : Type v} {Ccsteps : Type w}
    {prior : Level6.PriorStep Prior} {level8 : Level8.Wrapper.LocalChecks Trace Ccsteps}
    {localCheck : LocalGuard} (priorSound : prior.Sound)
    (traceSound : level8.compileTrace.Sound) (ccstepSound : level8.ccstepList.Sound)
    (localSound : WorldGuard.Sound localCheck) {ctx : Context} {worlds : List World}
    {defs : List Definition} (ready : SourceContext ctx) (defsOk : DefinitionsOk ctx defs)
    (worldsReady : WorldsOk ctx worlds) {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : StepExtras Prior Trace Ccsteps}
    (accepted : step prior level8 localCheck ctx worlds defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  unfold step at accepted
  split at accepted
  · cases extras <;> try contradiction
    exact localSound ready worldsReady accepted proved
  · cases extras <;> try contradiction
    exact Level8.Wrapper.step_derives priorSound traceSound ccstepSound ready defsOk accepted proved

end Silmaril.Milawa.Level9.Wrapper.Proofs
