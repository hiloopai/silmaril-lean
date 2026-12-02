module

public import Silmaril.Logic.Milawa.Level8.Wrapper.Defs
import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms
import Silmaril.Logic.Milawa.Level6.Context.Thms

public section

namespace Silmaril.Milawa.Level8.Wrapper.Proofs

open Silmaril.Milawa.ClauseRules
universe u v w

theorem toLevel7 {ctx : Context} (ready : SourceContext ctx) : Level7.SourceContext ctx :=
  Level7.SourceContext.ofLevel6
    ⟨fun f m => ready.hasAxiom f (List.mem_cons_of_mem _ m),
      fun f m => ready.hasTheorem f (List.mem_cons_of_mem _ m), ready.arities⟩

theorem checkContextIff (ctx : Context) : checkContext ctx = true ↔ SourceContext ctx := by
  simp only [checkContext, Bool.and_eq_true, decide_eq_true_eq, Level7.checkContext_iff]
  constructor
  · rintro ⟨⟨lower, axiomEntry⟩, theoremEntry⟩
    have inherited := lower.toLevel6
    exact ⟨fun f m => (List.mem_cons.1 m).elim (· ▸ axiomEntry) (inherited.hasAxiom f),
      fun f m => (List.mem_cons.1 m).elim (· ▸ theoremEntry) (inherited.hasTheorem f),
      lower.arities⟩
  · intro ready
    exact ⟨⟨toLevel7 ready, ready.hasAxiom _ List.mem_cons_self⟩,
      ready.hasTheorem _ List.mem_cons_self⟩

theorem checkDefinitionsIff (ctx : Context) (defs : List Definition) :
    checkDefinitions ctx defs = true ↔ DefinitionsOk ctx defs := by
  simp only [checkDefinitions, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨s,a⟩,i⟩ => ⟨s,a,i⟩, fun ⟨s,a,i⟩ => ⟨⟨s,a⟩,i⟩⟩

theorem proofpIff {Core : Type u} (checks : CoreChecks Core) (ctx : Context)
    (input : Appeal Core) : proofp checks ctx input = true ↔ SourceGuard checks ctx input := by
  cases input with
  | mk method claim children extras =>
    cases extras with
    | none => simp [proofp, SourceGuard]
    | some pair =>
      cases pair
      simp [proofp, SourceGuard, checkContextIff, checkDefinitionsIff, Bool.and_eq_true, and_assoc]

theorem proofpContextToLevel7 {Core : Type u} {checks : CoreChecks Core}
    {ctx : Context} {input : Appeal Core} (accepted : proofp checks ctx input = true) :
    Level7.checkContext ctx = true := by
  obtain ⟨_, _, _, _, _, ready, _⟩ := (proofpIff checks ctx input).1 accepted
  exact (Level7.checkContext_iff ctx).2 (toLevel7 ready)

theorem proofpLevel7 {Prior : Type u} {prior : Level6.PriorStep Prior}
    {ctx : Context} {input : Appeal (Level7.Appeal Prior)}
    (accepted : proofp (CoreChecks.level7 prior) ctx input = true) :
    ∃ defs core, input.extras = some (defs, core) ∧
      (Level7.level prior).Accepts ctx core input.claim := by
  obtain ⟨_, _, defs, core, eq, ready, _, _, claim, tree⟩ := (proofpIff _ _ _).1 accepted
  exact ⟨defs, core, eq, Level7.accepts_iff.2 ⟨toLevel7 ready, tree, claim.symm⟩⟩

theorem stepDerives {Prior : Type u} {Trace : Type v} {Ccsteps : Type w}
    {prior : Level6.PriorStep Prior} {checks : LocalChecks Trace Ccsteps}
    (inherited : prior.Sound) (traceSound : checks.compileTrace.Sound)
    (ccstepSound : checks.ccstepList.Sound) {ctx : Context} {defs : List Definition}
    (ready : SourceContext ctx) (definitions : DefinitionsOk ctx defs)
    {method : Level1.Method} {claim : Formula} {children : List Formula}
    {extras : StepExtras Prior Trace Ccsteps}
    (accepted : step prior checks ctx defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  unfold step at accepted
  split at accepted
  · cases extras <;> try contradiction
    exact ccstepSound ready definitions accepted proved
  · cases extras <;> try contradiction
    exact traceSound ready definitions accepted proved
  · cases extras <;> try contradiction
    exact Level7.step_derives inherited (toLevel7 ready).toLevel6 accepted proved

end Silmaril.Milawa.Level8.Wrapper.Proofs
