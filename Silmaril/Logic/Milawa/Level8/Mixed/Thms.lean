module

public import Silmaril.Logic.Milawa.Level8.Mixed.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.Mixed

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

/-- The selected recipe checks follow from the live wrapper and the exact local
source guards, including when the recipe is nested inside another trace. -/
theorem source_step_inputs {ctx : Context} {defs : List Definition}
    (ready : Wrapper.SourceContext ctx) {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Extras}
    (guard : sourceStep ctx defs method claim children extras = true) :
    inputsOk (localContext ctx defs) extras = true :=
  Proofs.source_step_inputs ready guard

theorem checkStep_eq_sourceStep {ctx : Context} (ready : Wrapper.SourceContext ctx)
    (defs : List Definition) (method : Level1.Method) (claim : Formula)
    (children : List Formula) (extras : Extras) :
    checkStep ctx defs method claim children extras = sourceStep ctx defs method claim children extras := by
  by_cases guard : sourceStep ctx defs method claim children extras = true
  · simp [checkStep, guard, source_step_inputs ready guard]
  · simp [checkStep, Bool.eq_false_iff.mpr guard]

/-- With the ordered child proofs checked in the caller context, the
trace builder produces an appeal checked in that same context. -/
theorem compile_trace_witness {ctx : Context} {defs : List Definition}
    (ready : Wrapper.SourceContext ctx) {claim : Formula} {children : List Level1.Appeal}
    {trace : Trace}
    (guard : compileTraceGuard (localContext ctx defs) claim (children.map Level1.Appeal.claim) trace = true)
    (inputs : traceInputsOk (localContext ctx defs) trace = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, trace.compile (localContext ctx defs) children = some proof ∧
      Level1.level.Accepts ctx proof claim :=
  Proofs.compile_trace_witness ready guard inputs checked

/-- The ordered CCStep fold returns a checked witness of the exact
claim, with the residual slot and forced slots determined by the guard. -/
theorem compile_ccsteps_witness {ctx : Context} {defs : List Definition}
    (ready : Wrapper.SourceContext ctx) {claim : Formula} {children : List Level1.Appeal}
    {first : CcStep} {rest : List CcStep}
    (guard : compileCcstepsGuard (localContext ctx defs) claim (children.map Level1.Appeal.claim)
      (first :: rest) = true)
    (inputs : (first :: rest).all (ccstepInputsOk (localContext ctx defs)) = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, compileCcsteps (localContext ctx defs) first rest children = some proof ∧
      Level1.level.Accepts ctx proof claim :=
  Proofs.compile_ccsteps_witness ready guard inputs checked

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
