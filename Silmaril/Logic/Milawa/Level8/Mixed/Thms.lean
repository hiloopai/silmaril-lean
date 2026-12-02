module

public import Silmaril.Logic.Milawa.Level8.Mixed.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.Mixed
import Silmaril.Proofs.Logic.Milawa.Level8.Mixed.Context

public section

namespace Silmaril.Milawa.Level8.Mixed

theorem compileTraceGuard_eq (ctx : Context) (claim : Formula) (children : List Level1.Appeal)
    (trace : Trace) :
    compileTraceGuard ctx claim (children.map Level1.Appeal.claim) trace =
      (RuleAppeal.mk "RW.COMPILE-TRACE" claim children (.compileTrace trace)).sourceGuard ctx :=
  Proofs.compileTraceGuard_eq ctx claim children trace

theorem compileCcstepsGuard_eq (ctx : Context) (claim : Formula) (children : List Level1.Appeal)
    (steps : List CcStep) :
    compileCcstepsGuard ctx claim (children.map Level1.Appeal.claim) steps =
      (RuleAppeal.mk "RW.CCSTEP-LIST-BLDR" claim children (.ccsteps steps)).sourceGuard ctx :=
  Proofs.compileCcstepsGuard_eq ctx claim children steps

/-- With the ordered child proofs checked in the caller context, the
trace builder produces an appeal checked in that same context. -/
theorem compile_trace_witness {ctx : Context} {defs : List Definition}
    (ready : Wrapper.SourceContext ctx) {claim : Formula} {children : List Level1.Appeal}
    {trace : Trace}
    (guard : compileTraceGuard (localContext ctx defs) claim (children.map Level1.Appeal.claim) trace = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, trace.compile (localContext ctx defs) children = some proof ∧
      Level1.level.Accepts ctx proof claim :=
  Proofs.compile_trace_witness ready guard checked

/-- The ordered CCStep fold returns a checked witness of the exact
claim, with the residual slot and forced slots determined by the guard. -/
theorem compile_ccsteps_witness {ctx : Context} {defs : List Definition}
    (ready : Wrapper.SourceContext ctx) {claim : Formula} {children : List Level1.Appeal}
    {first : CcStep} {rest : List CcStep}
    (guard : compileCcstepsGuard (localContext ctx defs) claim (children.map Level1.Appeal.claim)
      (first :: rest) = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, compileCcsteps (localContext ctx defs) first rest children = some proof ∧
      Level1.level.Accepts ctx proof claim :=
  Proofs.compile_ccsteps_witness ready guard checked

theorem local_accepts_iff {ctx : Context} {defs : List Definition} {proof : Level1.Appeal}
    {claim : Formula} :
    Level1.level.Accepts (localContext ctx defs) proof claim ↔ Level1.level.Accepts ctx proof claim :=
  Proofs.local_accepts_iff

theorem traceArities_of_context {ctx : Context} (ready : Wrapper.SourceContext ctx) :
    TraceArities ctx :=
  Proofs.traceArities ready

theorem sourceContext_local {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (defs : List Definition) : Wrapper.SourceContext (localContext ctx defs) :=
  Proofs.localSourceContext ready defs

theorem trace_facts_of_guard {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {trace : Trace} (guard : trace.guard ctx = true) : trace.contextFacts ctx :=
  Proofs.traceFacts ready trace guard

theorem literal_substitution_facts {ctx : Context} (ready : Wrapper.SourceContext ctx) :
    LiteralSubstitutionFacts ctx :=
  Proofs.literalSubstitutionFacts ready

theorem rewrite_facts_of_guard {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {step : CcStep} {trace : Trace} (evidence : step.evidence = .rewrite trace)
    (guard : step.guard ctx = true) : step.rewriteFacts ctx :=
  Proofs.rewriteFacts ready evidence guard

theorem compatible_rewrites {goal : Formula} {steps : List CcStep}
    (chain : CompatibleFrom goal steps) :
    ∀ step ∈ steps, ∃ trace, step.evidence = .rewrite trace :=
  Proofs.compatible_rewrites chain

/-- Check one node with already derived immediate claims. Higher levels can
supply child derivations from their active dispatcher. -/
theorem check_step_derives {ctx : Context} {defs : List Definition} (ready : Wrapper.SourceContext ctx)
    {method : Level1.Method} {claim : Formula} {children : List Formula} {extras : Extras}
    (guard : sourceStep ctx defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim :=
  Proofs.check_step_derives ready guard proved

theorem check_tree_derives {ctx : Context} (ready : Wrapper.SourceContext ctx) (defs : List Definition)
    (core : Core) (accepted : checkTree ctx defs core = true) : Level1.Derives ctx core.claim :=
  Proofs.check_tree_derives ready defs core accepted

theorem accepts_iff {ctx : Context} {input : Appeal} {claim : Formula} :
    level.Accepts ctx input claim ↔ proofp ctx input = true ∧ input.claim = claim := by
  by_cases checked : proofp ctx input = true <;> simp [Level.Accepts, level, checked]

/-- The checked wrapper's exact claim has a Level 1 witness in the original
caller context. This checker covers the supported typed trace fragment. -/
theorem check_witness {ctx : Context} {input : Appeal} {claim : Formula}
    (accepted : level.Accepts ctx input claim) :
    ∃ proof, Level1.level.Accepts ctx proof claim :=
  (accepts_iff.mp accepted).2 ▸ Proofs.check_witness (accepts_iff.mp accepted).1

theorem level_contract : level.Contract :=
  fun accepted => let ⟨_, checked⟩ := check_witness accepted; Level1.level_contract checked

theorem check_sound {ctx : Context} {input : Appeal} {claim : Formula}
    {interpret : Interpretation} (accepted : level.Accepts ctx input claim)
    (compatible : Level1.Compatible interpret) (satisfies : ctx.Satisfies interpret) :
    claim.Valid interpret :=
  level_contract.sound accepted compatible satisfies

end Silmaril.Milawa.Level8.Mixed
