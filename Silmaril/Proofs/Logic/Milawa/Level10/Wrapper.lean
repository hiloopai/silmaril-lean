module

public import Silmaril.Logic.Milawa.Level10.Wrapper.Defs
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms

public section

namespace Silmaril.Milawa.Level10.Wrapper.Proofs

open Silmaril.Milawa.ClauseRules

universe u v w p

theorem proofpLevel9Iff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) :
    proofp checks ctx input = true ↔ input.method = "LEVEL10.PROOFP" ∧
      Level9.Wrapper.proofp checks ctx { input with method := "LEVEL9.PROOFP" } = true := by
  rw [proofp, Level9.Wrapper.proofpWithMethod_iff, Level9.Wrapper.proofp,
    Level9.Wrapper.proofpWithMethod_iff]
  simp [Level9.Wrapper.SourceGuardWithMethod]

theorem stepDerives {Prior : Type u} {Trace : Type v} {Ccsteps : Type w} {Plan : Type p}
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
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  unfold step at accepted
  split at accepted
  · cases extras <;> try contradiction
    exact localSound ready worldsReady accepted proved
  · cases extras <;> try contradiction
    exact Level9.Wrapper.step_derives priorSound traceSound ccstepSound level9Sound ready
      defsOk worldsReady accepted proved

end Silmaril.Milawa.Level10.Wrapper.Proofs
