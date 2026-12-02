module

public import Silmaril.Logic.Milawa.Level11.Envelope.Compiler.Defs
public import Silmaril.Logic.Milawa.Level11.Wrapper.Defs
import Silmaril.Logic.Milawa.Level11.Envelope.Thms
import Silmaril.Logic.Milawa.Level11.Wrapper.Thms
import Silmaril.Logic.Milawa.Level11.Checked.Thms
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Context.Thms

public section

namespace Silmaril.Milawa.Level11.Envelope.Proofs

private theorem subset_of_all {xs ys : List Formula}
    (h : xs.all (fun f => decide (f ∈ ys)) = true) : xs ⊆ ys :=
  fun _ hf => of_decide_eq_true (List.all_eq_true.mp h _ hf)

theorem toInduct {ctx : Context} (ready : SourceContext ctx) :
    Induct.SourceObligations ctx :=
  ⟨fun f h => ready.hasAxiom f (subset_of_all (by decide) h),
    fun f h => ready.hasTheorem f (subset_of_all (by decide) h)⟩

theorem toFertilize {ctx : Context} (ready : SourceContext ctx) :
    Fertilize.SourceObligations ctx :=
  ⟨fun f h => ready.hasAxiom f (subset_of_all (by decide) h),
    fun f h => ready.hasTheorem f (subset_of_all (by decide) h)⟩

theorem toConditionalEqsubst {ctx : Context} (ready : SourceContext ctx) :
    ConditionalEqsubst.SourceObligations ctx :=
  ⟨fun f h => ready.hasAxiom f (subset_of_all (by decide) h),
    fun f h => ready.hasTheorem f (subset_of_all (by decide) h)⟩

theorem toElim {ctx : Context} (ready : SourceContext ctx) : Elim.SourceObligations ctx :=
  ⟨fun f h => ready.hasAxiom f (subset_of_all (by decide) h),
    fun f h => ready.hasTheorem f (subset_of_all (by decide) h)⟩

/-- The compiler needs actual witnesses for the INDUCT bridge formulas. -/
def toCompilerEnvironment {ctx : Context} (ready : SourceContext ctx) :
    CompilerEnvironment ctx :=
  let arities := (Envelope.SourceContext.toLevel10 ready).arities
  ⟨Induct.sourceEnvironment arities.ifArity arities.equalArity (toInduct ready),
    ⟨arities.equalArity, arities.notArity, toFertilize ready⟩,
    ⟨arities.equalArity, arities.notArity, toConditionalEqsubst ready⟩,
    ⟨ready.arities ("CAR", 1) (by decide), ready.arities ("CDR", 1) (by decide),
      ready.arities ("CONSP", 1) (by decide), ready.arities ("CONS", 2) (by decide), toElim ready⟩⟩

def toCompilerContext {ctx : Context} (ready : SourceContext ctx) : CompilerContext ctx :=
  ⟨toCompilerEnvironment ready, (Level8.Wrapper.SourceContext.toLevel7 (Envelope.SourceContext.toLevel10 ready)).toLevel6⟩

/-- The existing local wrapper reads context-owned definitions. It needs
those facts separately when the envelope has its own definition spine. -/
theorem toLocalStaticFacts {ctx : Context} (ready : SourceContext ctx)
    {worlds : List World} (worldsReady : worldsOk ctx worlds = true)
    (contextDefs : DefinitionsOk ctx ctx.definitions) : Wrapper.StaticFacts ctx worlds :=
  ⟨fun entry h => ready.arities entry (show entry ∈ Source.fixedArities from h),
    fun d h => ⟨contextDefs.shape d h, contextDefs.arities d h, contextDefs.included d h⟩,
    worldsReady, toInduct ready, toFertilize ready, toConditionalEqsubst ready, toElim ready⟩

theorem localStaticOk {ctx : Context} (ready : SourceContext ctx)
    {worlds : List World} (worldsReady : worldsOk ctx worlds = true)
    (contextDefs : DefinitionsOk ctx ctx.definitions) : Wrapper.staticOk ctx worlds = true :=
  Wrapper.staticOk_iff.mpr (toLocalStaticFacts ready worldsReady contextDefs)

private theorem bridgeListed (source : Bridge.Source) :
    if source.method = .axiom then source.formula ∈ Source.axiomGates
    else source.formula ∈ Source.theoremGates := by
  cases source <;> decide

private theorem bridgeArity {ctx : Context} (ready : SourceContext ctx) (source : Bridge.Source) :
    source.formula.wellFormed ctx.hasArity = true := by
  have ar := (Envelope.SourceContext.toLevel10 ready).arities
  cases source <;>
    simp [Bridge.Source.formula, Formula.wellFormed, Term.wellFormed, Arguments.wellFormed, Arguments.length,
      literal, unary, call2, ifTerm, nilTerm, trueTerm, variableName, functionName,
      ar.ifArity, ar.equalArity, ar.iffArity, ar.notArity]

private theorem bridgeOk {ctx : Context} (ready : SourceContext ctx) (source : Bridge.Source) :
    source.ok ctx = true := by
  have wf := bridgeArity ready source
  have syntaxOk : source.formula.syntaxOk = true := by cases source <;> decide
  have listed := bridgeListed source
  cases source <;> simp only [Bridge.Source.method, reduceCtorEq, ite_true, ite_false] at listed
  all_goals
    simp only [Bridge.Source.ok, Bridge.Source.method, Level1.step, Bool.and_eq_true,
      syntaxOk, wf, decide_eq_true_eq, true_and]
    first
    | exact ready.hasAxiom _ listed
    | exact ready.hasTheorem _ listed

theorem useEnvOk {ctx : Context} (ready : SourceContext ctx) :
    Bridge.useEnvOk ctx = true := by
  have ar := (Envelope.SourceContext.toLevel10 ready).arities
  simp [Bridge.useEnvOk, ar.ifArity, ar.equalArity, ar.notArity, List.all_eq_true, bridgeOk ready]

theorem cleanupEnvOk {ctx : Context} (ready : SourceContext ctx) :
    Bridge.cleanupEnvOk ctx = true := by
  have ar := (Envelope.SourceContext.toLevel10 ready).arities
  simp [Bridge.cleanupEnvOk, ar.ifArity, ar.equalArity, ar.notArity, ar.iffArity,
    List.all_eq_true, bridgeOk ready]

private theorem crewriteEnvOk {ctx : Context} (ready : SourceContext ctx) (forces : List Formula) :
    Rewrite.Conditional.mixedBridgeOk ctx forces = true := by
  have lower := Envelope.SourceContext.toLevel10 ready
  have tables := (Level10.Wrapper.checkContext_iff ctx).mpr lower
  simp [Rewrite.Conditional.mixedBridgeOk, tables, Bridge.formulaEnvOk, lower.arities.ifArity,
    lower.arities.equalArity, List.all_eq_true, bridgeOk ready]

theorem historyBridges {ctx : Context} (ready : SourceContext ctx) (skeleton : Level11.Skeleton) :
    skeleton.bridgeOk ctx = true := by
  have rewriteTables := (Level9.Wrapper.checkContext_iff ctx).mpr
    (show Level9.Wrapper.SourceContext ctx from Envelope.SourceContext.toLevel10 ready)
  have stepReady (tactic : Level11.Tactic) (old current : Level11.Goals) :
      tactic.bridgeOk ctx old current = true := by
    cases tactic <;> simp [Level11.Tactic.bridgeOk, cleanupEnvOk ready, useEnvOk ready,
      crewriteEnvOk ready, rewriteTables]
  induction skeleton with
  | original _ => rfl
  | step current tactic history previous =>
    exact Bool.and_eq_true_iff.mpr ⟨stepReady tactic history.goals current, previous⟩

theorem compilerTrace_goals (trace : Level11.Skeleton) :
    (compilerTrace trace).goals = trace.goals := by cases trace <;> rfl

theorem compilerTrace_originalGoals (trace : Level11.Skeleton) :
    (compilerTrace trace).originalGoals = trace.originalGoals := by
  induction trace with
  | original goals => rfl
  | step goals tactic history ih => exact ih

theorem compilerGoalFormulas (goals : Goals) :
    goalFormulas goals = Level11.goalFormulas goals := by
  cases goals <;> rfl

private theorem goalChecks (ctx : Context) (goals : Goals) :
    Level11.goalsOk ctx goals = true ↔
      goalsShapeOk goals = true ∧ goals.all (fun clause => clause.all (termAt ctx)) = true := by
  simp only [Level11.goalsOk, goalsShapeOk, List.all_eq_true, Bool.and_eq_true]
  constructor
  · intro h
    refine ⟨fun clause hc => ⟨(h clause hc).1, fun term ht => ?_⟩, fun clause hc => (h clause hc).2⟩
    exact Level11.termSyntax_of_arity ((h clause hc).2 term ht)
  · rintro ⟨shape, arities⟩ clause hc
    exact ⟨(shape clause hc).1, arities clause hc⟩

private theorem compilerEnvRowOk {ctx : Context} {tactic : Level11.Tactic} {old new : Goals} {worlds : List World}
    (ready : tactic.sourceStepOk ctx old new worlds = true) :
    (compilerEnvRow tactic).all (EnvironmentRow.check ctx) = true := by
  cases tactic with
  | world | cleanup | elim | distributeAll | splitFirst | splitAll | waterfall
  | crewriteFirst | crewriteAll | urewriteFirst | urewriteAll => rfl
  | use extra => exact (Bool.and_eq_true_iff.mp ready).2
  | generalizeFirst expr name =>
    cases old with
    | nil => contradiction
    | cons first rest =>
      simp only [Level11.Tactic.sourceStepOk, Bool.and_eq_true] at ready
      exact ready.1.1.1.1
  | generalizeAll expr name =>
    simp only [Level11.Tactic.sourceStepOk, Bool.and_eq_true] at ready
    exact ready.1.1.1.2
  | induct e =>
    simp only [Level11.Tactic.sourceStepOk, Induct.sourceStepOk, Bool.and_eq_true] at ready
    exact ready.1.1.2
  | fertilize e =>
    simp only [Level11.Tactic.sourceStepOk, Fertilize.sourceStepOk, Bool.and_eq_true] at ready
    exact ready.1.1.2
  | conditionalEqsubst variant e =>
    simp only [Level11.Tactic.sourceStepOk, ConditionalEqsubst.sourceStepOk, Bool.and_eq_true] at ready
    exact ready.1.1.2

theorem compilerTrace_check_iff (ctx : Context) (worlds : List World) (trace : Level11.Skeleton) :
    ((compilerTrace trace).shapeOk = true ∧
      (compilerTrace trace).stepsOk (compilerTacticChecks ctx) worlds = true ∧
      (compilerTrace trace).arityOk ctx = true ∧
      (compilerTrace trace).envOk compilerEnvRow ctx = true) ↔ trace.sourceOk ctx worlds = true := by
  induction trace with
  | original goals =>
    simp [compilerTrace, Trace.shapeOk, Trace.stepsOk, Trace.arityOk, Trace.envOk,
      Level11.Skeleton.sourceOk, goalChecks]
  | step goals tactic prev ih =>
    simp only [compilerTrace, Trace.shapeOk, Trace.stepsOk, Trace.arityOk, Trace.envOk,
      Bool.and_eq_true, compilerTrace_goals, compilerTacticChecks, Level11.Skeleton.sourceOk]
    constructor
    · rintro ⟨⟨shape, hs⟩, ⟨step, ho⟩, ⟨arity, ha⟩, _, he⟩
      exact ⟨⟨(goalChecks ctx goals).2 ⟨shape, arity⟩, step⟩, ih.1 ⟨hs, ho, ha, he⟩⟩
    · rintro ⟨⟨goalsOk, step⟩, prevOk⟩
      obtain ⟨shape, arity⟩ := (goalChecks ctx goals).1 goalsOk
      obtain ⟨hs, ho, ha, he⟩ := ih.2 prevOk
      exact ⟨⟨shape, hs⟩, ⟨step, ho⟩, ⟨arity, ha⟩, compilerEnvRowOk step, he⟩

theorem compilerSkeletonOk_iff (ctx : Context) (worlds : List World) (trace : Level11.Skeleton)
    (claim : Formula) (children : List Formula) :
    skeletonOk (compilerTacticChecks ctx) ctx worlds (compilerTrace trace) claim children = true ↔
      Level11.sourceAccepts ctx "TACTIC.COMPILE-SKELETON" trace claim children worlds = true := by
  rw [skeletonOk_iff, Level11.sourceAccepts_iff]
  simp only [SkeletonGuard, compilerTrace_goals, compilerTrace_originalGoals, compilerGoalFormulas,
    compilerTacticChecks, true_and]
  constructor
  · rintro ⟨shape, steps, arities, env, original, current⟩
    exact ⟨(compilerTrace_check_iff ctx worlds trace).1 ⟨shape, steps, arities, env⟩, original, current⟩
  · rintro ⟨ok, original, current⟩
    obtain ⟨shape, steps, arities, env⟩ := (compilerTrace_check_iff ctx worlds trace).2 ok
    exact ⟨shape, steps, arities, env, original, current⟩

end Silmaril.Milawa.Level11.Envelope.Proofs
