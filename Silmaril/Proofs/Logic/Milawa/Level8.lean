module

public import Silmaril.Logic.Milawa.Level8.Witness.Defs
public import Silmaril.Logic.Milawa.Level8.TraceStep.Thms
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
public import Silmaril.Logic.Milawa.Level8.EqTrace.Thms
public import Silmaril.Logic.Milawa.Level8.Congruence.Thms
public import Silmaril.Logic.Milawa.Level8.RuleTrace.Conditional.Thms
public import Silmaril.Logic.Milawa.Level8.RewriteIf.Thms
public import Silmaril.Logic.Milawa.Level1.Thms
public import Silmaril.Logic.Milawa.RulePremises.Thms
import all Silmaril.Logic.Milawa.Level8.Witness.Defs
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.RewriteIf.Defs

public section

namespace Silmaril.Milawa.Level8.Proofs

theorem ccstep_contradiction_guard_iff (term : Term) (box : Hypbox) (trace : EqTrace.Tree)
    (ctx : Context) :
    (CcStep.mk term box (.contradiction trace)).guard ctx = true ↔
      termAtbl ctx term = true ∧ EqTrace.sourceGuard ctx box trace = true ∧
        EqTrace.contradictionGuard trace.ends = true := by
  simp [CcStep.guard, EqTrace.sourceGuard, Bool.and_eq_true, and_assoc]

private theorem contradiction_expansion_accepted {ctx : Context} {term : Term}
    {box : Hypbox} {trace : EqTrace.Tree} {goal : Formula} {proof : Level1.Appeal}
    (termWF : termAtbl ctx term = true) (hypbox : box.formula = some goal)
    (accepted : Level1.level.Accepts ctx proof goal) :
    Level1.level.Accepts ctx (expandContradiction term box proof)
      (CcStep.mk term box (.contradiction trace)).originalGoal := by
  have litWF : (literal term).wellFormed ctx.hasArity = true :=
    Inference.pequal_formed termWF (by rfl : termAtbl ctx nilTerm = true)
  rcases box with ⟨left, right⟩
  cases left with
  | nil =>
    cases right with
    | nil => contradiction
    | cons head tail =>
      obtain rfl := Option.some.inj hypbox
      exact Inference.expansion litWF accepted
  | cons head tail =>
    cases right with
    | nil =>
      obtain rfl := Option.some.inj hypbox
      exact Inference.expansion litWF accepted
    | cons rightHead rightTail =>
      obtain rfl := Option.some.inj hypbox
      exact Inference.associativity (Inference.expansion litWF accepted)

theorem ccstep_contradiction_witness {ctx : Context} {term : Term} {box : Hypbox}
    {trace : EqTrace.Tree} (guard : (CcStep.mk term box (.contradiction trace)).guard ctx = true)
    (facts : CcStepContradictionFacts ctx box trace) :
    ∃ witness, contradictionWitness term box trace = some witness ∧
      Level1.level.Accepts ctx witness (CcStep.mk term box (.contradiction trace)).originalGoal := by
  obtain ⟨termWF, source, contradictory⟩ := (ccstep_contradiction_guard_iff term box trace ctx).mp guard
  obtain ⟨goal, recipe, formula, prepared⟩ :=
    EqTrace.prepare_contradiction_of_guard source contradictory
  have compiled : ccstepRefutation box trace = some ⟨goal, recipe⟩ := by
    simpa [EqTrace.prepareContradiction, EqTrace.prepare, source, ccstepRefutation] using prepared
  exact ⟨_, by simp [contradictionWitness, compiled],
    contradiction_expansion_accepted termWF formula (recipe.witness_accepted (facts recipe compiled))⟩

theorem compatibleFrom_iff (goal : Formula) (steps : List CcStep) :
    compatibleFrom goal steps = true ↔ CompatibleFrom goal steps := by
  induction steps generalizing goal with
  | nil => exact ⟨fun _ => .nil _, fun _ => rfl⟩
  | cons step rest ih =>
    simp only [compatibleFrom, Bool.and_eq_true, beq_iff_eq, ih]
    exact ⟨fun ⟨h, next⟩ => .cons h next,
      fun h => by cases h with | cons h next => exact ⟨h, next⟩⟩

theorem ccsteps_guard_iff (input : RuleAppeal) (ctx : Context) (first : CcStep) (rest : List CcStep)
    (payload : input.payload = .ccsteps (first :: rest)) :
    input.sourceGuard ctx = true ↔
      input.method = "RW.CCSTEP-LIST-BLDR" ∧ input.conclusion.syntaxOk = true ∧
      first.guard ctx = true ∧ (∀ step ∈ rest, step.guard ctx = true) ∧
      CompatibleFrom first.originalGoal rest ∧
      input.conclusion = (rest.getLast?.getD first).originalGoal ∧
      input.children.map Level1.Appeal.claim = (ccstepPremises first rest).ordered := by
  simp [RuleAppeal.sourceGuard, payload, Payload.method, List.all_eq_true, compatibleFrom_iff, and_assoc]

theorem ccstep_contradiction_lower {ctx : Context} {input : RuleAppeal}
    {term : Term} {box : Hypbox} {trace : EqTrace.Tree}
    (payload : input.payload = .ccsteps [CcStep.mk term box (.contradiction trace)])
    (guard : input.sourceGuard ctx = true) (facts : CcStepContradictionFacts ctx box trace) :
    ∃ witness, input.lower ctx = some witness ∧ Level1.level.Accepts ctx witness input.conclusion := by
  let step := CcStep.mk term box (.contradiction trace)
  obtain ⟨_, _, stepGuard, _, _, root, ordered⟩ := (ccsteps_guard_iff input ctx step [] payload).mp guard
  obtain ⟨witness, built, accepted⟩ := ccstep_contradiction_witness stepGuard facts
  have noClaims : input.children.map Level1.Appeal.claim = [] := by
    simpa [step, ccstepPremises, CcStep.residualGoal, CcStep.forcedGoals, RulePremises.ordered,
      keepLast] using ordered
  have children := List.map_eq_nil_iff.mp noClaims
  have accepted : Level1.level.Accepts ctx witness input.conclusion := by
    simpa [root, step] using accepted
  obtain ⟨checked, claim⟩ := Level1.accepts_iff.mp accepted
  exact ⟨witness, by
    simp [RuleAppeal.lower, RuleAppeal.candidate, guard, payload, children,
      ccstepWitness, built, foldSteps, Level1.Appeal.checkForest, checked, claim], accepted⟩

theorem compile_trace_guard_iff (input : RuleAppeal) (ctx : Context) (trace : Trace)
    (payload : input.payload = .compileTrace trace) :
    input.sourceGuard ctx = true ↔
      input.method = "RW.COMPILE-TRACE" ∧ input.conclusion.syntaxOk = true ∧
      trace.guard ctx = true ∧ input.conclusion = trace.formula ∧
      input.children.map Level1.Appeal.claim = keepLast trace.forced := by
  simp [RuleAppeal.sourceGuard, payload, Payload.method, and_assoc]

theorem forced_mem (first : CcStep) (rest : List CcStep) {step : CcStep} {f : Formula}
    (member : step ∈ first :: rest) (forced : f ∈ step.forcedGoals) :
    f ∈ (ccstepPremises first rest).forced := by
  apply (mem_keepLast f _).mpr
  rcases List.mem_cons.mp member with rfl | later
  · exact List.mem_append_left _ forced
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨step, later, forced⟩)

theorem lower_spec {input : RuleAppeal} {ctx : Context} {witness : Level1.Appeal}
    (lowered : input.lower ctx = some witness) :
    input.sourceGuard ctx = true ∧ Level1.Appeal.checkForest ctx input.children = true ∧
      Level1.level.Accepts ctx witness input.conclusion := by
  unfold RuleAppeal.lower at lowered
  by_cases childrenOk : Level1.Appeal.checkForest ctx input.children = true
  · cases found : input.candidate ctx with
    | none => simp [childrenOk, found] at lowered
    | some candidate =>
      by_cases ok : candidate.claim = input.conclusion ∧ candidate.checkTree ctx = true
      · simp [childrenOk, found, ok.1, ok.2] at lowered
        subst witness
        refine ⟨?_, childrenOk, Level1.accepts_iff.mpr ⟨ok.2, ok.1⟩⟩
        by_cases sourceOk : input.sourceGuard ctx = true
        · exact sourceOk
        · simp [RuleAppeal.candidate, sourceOk] at found
      · simp_all
  · simp [childrenOk] at lowered

def refines : ruleLevel.Refines Level1.level := by
  refine ⟨fun ctx input => input.lower ctx, ?_⟩
  intro ctx input conclusion accepted
  cases found : input.lower ctx with
  | none => simp [Level.Accepts, ruleLevel, found] at accepted
  | some witness =>
    have exactRoot : witness.claim = conclusion := by
      simpa [Level.Accepts, ruleLevel, found] using accepted
    have check := (Level1.accepts_iff.mp (lower_spec found).2.2).1
    exact ⟨witness, rfl, Level1.accepts_iff.mpr ⟨check, exactRoot⟩⟩

theorem source_guard_of_accepts {input : RuleAppeal} {ctx : Context} {f : Formula}
    (accepted : ruleLevel.Accepts ctx input f) : input.sourceGuard ctx = true ∧ f = input.conclusion := by
  obtain ⟨witness, lowered, accepts⟩ := refines.preserves accepted
  change input.lower ctx = some witness at lowered
  have spec := lower_spec lowered
  exact ⟨spec.1, (Level1.accepts_iff.mp accepts).2.symm.trans (Level1.accepts_iff.mp spec.2.2).2⟩

theorem accepts_iff {input : RuleAppeal} {ctx : Context} {f : Formula} :
    ruleLevel.Accepts ctx input f ↔ f = input.conclusion ∧
      Level1.Appeal.checkForest ctx input.children = true ∧
      ∃ witness, input.candidate ctx = some witness ∧ Level1.level.Accepts ctx witness f := by
  constructor
  · intro accepts
    obtain ⟨witness, lowered, accepted⟩ := refines.preserves accepts
    change input.lower ctx = some witness at lowered
    have ⟨_, childrenOk, _⟩ := lower_spec lowered
    refine ⟨(source_guard_of_accepts accepts).2, childrenOk, witness, ?_, accepted⟩
    unfold RuleAppeal.lower at lowered
    cases found : input.candidate ctx with
    | none => simp [childrenOk, found] at lowered
    | some candidate =>
      simp [childrenOk, found] at lowered
      exact congrArg some lowered.2
  · rintro ⟨rfl, childrenOk, witness, found, accepted⟩
    have ⟨checked, root⟩ := Level1.accepts_iff.mp accepted
    simp [Level.Accepts, ruleLevel, RuleAppeal.lower, childrenOk, found, checked, root]

theorem guard_header {trace : Trace} {ctx : Context} (guard : trace.guard ctx = true) :
    trace.header.atbl ctx = true := by
  cases trace <;> simp only [Trace.guard, Bool.and_eq_true, and_assoc] at guard
  case unconditionalRule app =>
    exact ((app.sourceGuard_iff ctx).mp ((app.unconditionalGuard_iff ctx).mp guard).1).2.2
  case conditionalRule app children =>
    let step := conditionalRuleStep app children
    exact ((app.sourceGuard_iff ctx).mp ((step.sourceGuard_iff ctx).mp guard.1).1).2.2
  case unconditionalIfSame => exact RewriteIf.Step.guard_target guard.1
  case rewriteIf => exact RewriteIf.Step.guard_target guard.1
  all_goals exact guard.1

private theorem guards_iff (children : List Trace) (ctx : Context) :
    Trace.guards children ctx = true ↔ ∀ child ∈ children, child.guard ctx = true := by
  induction children with
  | nil => simp [Trace.guards]
  | cons child rest ih => simp [Trace.guards, Bool.and_eq_true, ih]

theorem congruence_guard_iff (h : TraceHeader) (kind : Congruence.Kind)
    (children : List Trace) (ctx : Context) :
    (Trace.congruence h kind children).guard ctx = true ↔
      (congruenceStep h kind children).sourceGuard ctx = true ∧
        ∀ child ∈ children, child.guard ctx = true := by
  simp only [Trace.guard, Congruence.Step.sourceGuard, Bool.and_eq_true, guards_iff]
  constructor
  · rintro ⟨⟨wf, recursive⟩, matching⟩
    refine ⟨⟨⟨matching, wf⟩, List.all_eq_true.mpr ?_⟩, recursive⟩
    intro header mem
    obtain ⟨child, inChildren, rfl⟩ := List.mem_map.mp mem
    exact guard_header (recursive child inChildren)
  · rintro ⟨⟨⟨matching, wf⟩, _⟩, recursive⟩
    exact ⟨⟨wf, recursive⟩, matching⟩

theorem conditionalRule_guard_iff (app : RuleTrace.Application) (children : List Trace)
    (ctx : Context) :
    (Trace.conditionalRule app children).guard ctx = true ↔
      (conditionalRuleStep app children).sourceGuard ctx = true ∧
        ∀ child ∈ children, child.guard ctx = true := by
  simp only [Trace.guard, Bool.and_eq_true, guards_iff]

theorem mem_mergeForced (f : Formula) (left right : List Formula) :
    f ∈ mergeForced left right ↔ f ∈ left ∨ f ∈ right := by
  cases left <;> cases right <;> simp [mergeForced, or_assoc, or_left_comm]

private theorem force_found {ctx : Context} {goal : Formula} {forced : List Level1.Appeal}
    (checked : ∀ proof ∈ forced, proof.checkTree ctx = true)
    (available : goal ∈ forced.map Level1.Appeal.claim) :
    ∃ proof, (forced.find? fun appeal => appeal.claim == goal) = some proof ∧
      Level1.level.Accepts ctx proof goal := by
  induction forced with
  | nil => simp at available
  | cons head tail ih =>
    by_cases here : head.claim = goal
    · exact ⟨head, by simp [here], Level1.accepts_iff.mpr ⟨checked head (by simp), here⟩⟩
    · have later : goal ∈ tail.map Level1.Appeal.claim := by
        simpa [Ne.symm here] using available
      obtain ⟨proof, found, accepted⟩ := ih (fun p mem => checked p (by simp [mem])) later
      exact ⟨proof, by simp [here, found], accepted⟩

theorem assumptions_recipe_of_guard {ctx : Context} {h : TraceHeader} {extras : EqTrace.Tree}
    (guard : (Trace.assumptions h extras).guard ctx = true) :
    ∃ recipe, assumptionsRecipe h extras = some recipe := by
  simp only [Trace.guard, Bool.and_eq_true, beq_iff_eq] at guard
  obtain ⟨⟨_, reversed⟩, source⟩ := guard
  obtain ⟨recipe, prepared⟩ := EqTrace.prepare_of_guard source
  have compiled : EqTrace.compileTree h.box extras = some recipe := by
    simpa [EqTrace.prepare, source] using prepared
  simp [assumptionsRecipe, reversed, compiled] <;> exact ⟨_, rfl⟩

mutual
  theorem compile_accepted {trace : Trace} {ctx : Context} {forced : List Level1.Appeal}
      (guard : trace.guard ctx = true) (arities : TraceArities ctx) (facts : trace.contextFacts ctx)
      (checked : ∀ proof ∈ forced, proof.checkTree ctx = true)
      (available : ∀ f ∈ trace.forced, f ∈ forced.map Level1.Appeal.claim) :
      ∃ proof, trace.compile ctx forced = some proof ∧ Level1.level.Accepts ctx proof trace.formula := by
    cases trace with
    | leaf h method =>
      have ⟨wf, matching⟩ := Bool.and_eq_true_iff.mp guard
      cases method with
      | fail => exact ⟨_, rfl, failWitness_accepted arities wf matching facts⟩
      | beta => exact ⟨_, rfl, betaWitness_accepted arities wf matching facts⟩
      | force => exact force_found checked (available h.formula (by simp [Trace.forced]))
    | transitivity h first second =>
      simp only [Trace.guard, Bool.and_eq_true, and_assoc] at guard
      obtain ⟨wf, firstGuard, secondGuard, matching⟩ := guard
      have ⟨schema, firstFacts, secondFacts⟩ := facts
      have firstWF := guard_header firstGuard
      have secondWF := guard_header secondGuard
      obtain ⟨left, foundLeft, checkedLeft⟩ := compile_accepted firstGuard arities firstFacts checked
        (fun f mem => available f ((mem_mergeForced f _ _).mpr (.inl mem)))
      obtain ⟨right, foundRight, checkedRight⟩ := compile_accepted secondGuard arities secondFacts checked
        (fun f mem => available f ((mem_mergeForced f _ _).mpr (.inr mem)))
      have stepGuard : (TransitivityStep.mk h first.header second.header).sourceGuard ctx = true := by
        simp [TransitivityStep.sourceGuard, wf, firstWF, secondWF, matching]
      exact ⟨_, by simp [Trace.compile, foundLeft, foundRight],
        TransitivityStep.witness_accepted stepGuard (mode_arity arities h.iffp) schema
          checkedLeft checkedRight⟩
    | weakening h child =>
      simp only [Trace.guard, Bool.and_eq_true, and_assoc] at guard
      obtain ⟨wf, childGuard, matching⟩ := guard
      have childWF := guard_header childGuard
      obtain ⟨proof, found, accepted⟩ := compile_accepted childGuard arities facts checked available
      have stepGuard : (WeakeningStep.mk h child.header).sourceGuard ctx = true := by
        simp [WeakeningStep.sourceGuard, wf, childWF, matching]
      exact ⟨_, by simp [Trace.compile, found], WeakeningStep.witness_accepted stepGuard accepted⟩
    | specialIf h branch condition selected =>
      simp only [Trace.guard, Bool.and_eq_true, and_assoc] at guard
      obtain ⟨wf, testGuard, branchGuard, matching⟩ := guard
      have ⟨builderFacts, testFacts, branchFacts⟩ := facts
      obtain ⟨test, testFound, testOK⟩ := compile_accepted testGuard arities testFacts checked
        (fun f mem => available f ((mem_mergeForced f _ _).mpr (.inl mem)))
      obtain ⟨result, resultFound, resultOK⟩ := compile_accepted branchGuard arities branchFacts checked
        (fun f mem => available f ((mem_mergeForced f _ _).mpr (.inr mem)))
      exact ⟨_, by simp [Trace.compile, Trace.header, testFound, resultFound],
        ifWitness_accepted arities wf (guard_header testGuard) (guard_header branchGuard) matching
          builderFacts testOK resultOK⟩
    | not h child extras =>
      simp only [Trace.guard, Bool.and_eq_true, and_assoc] at guard
      obtain ⟨wf, childGuard, matching⟩ := guard
      have ⟨builderFacts, childFacts⟩ := facts
      obtain ⟨proof, found, accepted⟩ := compile_accepted childGuard arities childFacts checked available
      exact ⟨_, by simp [Trace.compile, Trace.header, found],
        notWitness_accepted arities wf (guard_header childGuard) matching builderFacts accepted⟩
    | negativeIf h arg =>
      have ⟨wf, matching⟩ := Bool.and_eq_true_iff.mp guard
      exact ⟨_, rfl, negativeIfWitness_accepted arities wf matching facts⟩
    | assumptions h extras =>
      obtain ⟨recipe, compiled⟩ := assumptions_recipe_of_guard guard
      exact ⟨recipe.appeal, by simp [Trace.compile, compiled],
        recipe.witness_accepted (facts recipe compiled)⟩
    | ground h depth =>
      let step : Ground.Step := ⟨h, depth⟩
      have source : step.sourceGuard ctx = true := by
        rw [Ground.Step.sourceGuard_fields]
        exact guard
      have accepted : Ground.level.Accepts ctx step step.header.formula := by
        simp [Level.Accepts, Ground.level, source, Ground.ProofFacts.guard facts]
      obtain ⟨proof, compiled, checked⟩ := Ground.reduce_accepted accepted
      exact ⟨proof, compiled, checked⟩
    | unconditionalRule app =>
      exact ⟨_, rfl, app.unconditional_accepted guard facts⟩
    | conditionalRule app children =>
      have ⟨source, recursive⟩ := (conditionalRule_guard_iff app children ctx).mp guard
      have ⟨output, hypotheses, childFacts⟩ := facts
      obtain ⟨proofs, compiled, claims, forest⟩ :=
        compileList_accepted ((guards_iff children ctx).mpr recursive) arities childFacts checked available
      let step := conditionalRuleStep app children
      have ordered : step.OrderedChildren ctx proofs := ⟨by
        change proofs.map Level1.Appeal.claim = (children.map Trace.header).map TraceHeader.formula
        rw [List.map_map]
        exact claims, forest⟩
      obtain ⟨proof, built, accepted⟩ := step.compile_accepted source hypotheses output ordered
      exact ⟨proof, by simp [Trace.compile, compiled, show (conditionalRuleStep app children).compile proofs =
        some proof from built], accepted⟩
    | unconditionalIfSame h term yes no =>
      simp only [Trace.guard, Bool.and_eq_true, and_assoc] at guard
      obtain ⟨source, yesGuard, noGuard⟩ := guard
      obtain ⟨builder, yesFacts, noFacts⟩ := facts
      obtain ⟨yp, yFound, yOK⟩ := compile_accepted yesGuard arities yesFacts checked
        (fun f mem => available f ((mem_mergeForced f _ _).mpr (.inl mem)))
      obtain ⟨np, nFound, nOK⟩ := compile_accepted noGuard arities noFacts checked
        (fun f mem => available f ((mem_mergeForced f _ _).mpr (.inr mem)))
      obtain ⟨proof, built, accepted⟩ :=
        RewriteIf.Step.compile_accepted source arities builder (test := none) rfl yOK nOK
      exact ⟨proof, by simp [Trace.compile, yFound, nFound, built], accepted⟩
    | rewriteIf h kind test yes no =>
      simp only [Trace.guard, Bool.and_eq_true, and_assoc] at guard
      obtain ⟨source, testGuard, yesGuard, noGuard⟩ := guard
      obtain ⟨builder, testFacts, yesFacts, noFacts⟩ := facts
      have branchAvailable : ∀ f ∈ mergeForced yes.forced no.forced, f ∈ forced.map Level1.Appeal.claim :=
        fun f mem => available f ((mem_mergeForced f _ _).mpr (.inr mem))
      obtain ⟨tp, tFound, tOK⟩ := compile_accepted testGuard arities testFacts checked
        (fun f mem => available f ((mem_mergeForced f _ _).mpr (.inl mem)))
      obtain ⟨yp, yFound, yOK⟩ := compile_accepted yesGuard arities yesFacts checked
        (fun f mem => branchAvailable f ((mem_mergeForced f _ _).mpr (.inl mem)))
      obtain ⟨np, nFound, nOK⟩ := compile_accepted noGuard arities noFacts checked
        (fun f mem => branchAvailable f ((mem_mergeForced f _ _).mpr (.inr mem)))
      obtain ⟨proof, built, accepted⟩ :=
        RewriteIf.Step.compile_accepted source arities builder (test := some tp) ⟨tp, rfl, tOK⟩ yOK nOK
      exact ⟨proof, by simp [Trace.compile, tFound, yFound, nFound, built], accepted⟩
    | congruence h kind children =>
      have ⟨source, guards⟩ := (congruence_guard_iff h kind children ctx).mp guard
      have ⟨builderFacts, childFacts⟩ := facts
      have ⟨proofs, compiled, claims, forest⟩ :=
        compileList_accepted ((guards_iff children ctx).mpr guards) arities childFacts checked available
      let step := congruenceStep h kind children
      have reduction := (step.reductionGuard_iff ctx).mpr
        ⟨source, arities.equal, fun _ => arities.iff, builderFacts⟩
      have ordered : step.OrderedChildren ctx proofs := ⟨by
        change proofs.map Level1.Appeal.claim = (children.map Trace.header).map TraceHeader.formula
        rw [List.map_map]
        exact claims, forest⟩
      obtain ⟨proof, built, accepted⟩ := step.witness_accepted reduction ordered
      exact ⟨proof, by simp [Trace.compile, compiled, show (congruenceStep h kind children).witness proofs =
        some proof from built], accepted⟩
  termination_by structural trace

  private theorem compileList_accepted {children : List Trace} {ctx : Context} {forced : List Level1.Appeal}
      (guards : Trace.guards children ctx = true) (arities : TraceArities ctx)
      (facts : Trace.contextFactsList ctx children)
      (checked : ∀ proof ∈ forced, proof.checkTree ctx = true)
      (available : ∀ f ∈ Trace.forcedList children, f ∈ forced.map Level1.Appeal.claim) :
      ∃ proofs, Trace.compileList ctx forced children = some proofs ∧
        proofs.map Level1.Appeal.claim = children.map Trace.formula ∧
        Level1.Appeal.checkForest ctx proofs = true := by
    cases children with
    | nil => exact ⟨[], rfl, rfl, rfl⟩
    | cons child rest =>
      have ⟨firstGuard, restGuard⟩ := Bool.and_eq_true_iff.mp guards
      have ⟨firstFacts, restFacts⟩ := facts
      obtain ⟨proof, firstFound, firstAccepted⟩ := compile_accepted firstGuard arities firstFacts checked
        (fun f mem => available f ((mem_mergeForced f _ _).mpr (.inl mem)))
      obtain ⟨proofs, restFound, restClaims, restChecked⟩ :=
        compileList_accepted restGuard arities restFacts checked
          (fun f mem => available f ((mem_mergeForced f _ _).mpr (.inr mem)))
      obtain ⟨firstChecked, firstClaim⟩ := Level1.accepts_iff.mp firstAccepted
      exact ⟨proof :: proofs, by simp [Trace.compileList, firstFound, restFound],
        by simp [firstClaim, restClaims], Bool.and_eq_true_iff.mpr ⟨firstChecked, restChecked⟩⟩
  termination_by structural children
end

theorem checked_of_mem {ctx : Context} {proofs : List Level1.Appeal}
    (checked : Level1.Appeal.checkForest ctx proofs = true) (proof : Level1.Appeal)
    (mem : proof ∈ proofs) : proof.checkTree ctx = true := by
  induction proofs with
  | nil => simp at mem
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp checked
    rcases List.mem_cons.mp mem with rfl | later
    · exact first
    · exact ih rest later

theorem compile_trace_lower {ctx : Context} {input : RuleAppeal} {trace : Trace}
    (payload : input.payload = .compileTrace trace) (guard : input.sourceGuard ctx = true)
    (arities : TraceArities ctx) (facts : trace.contextFacts ctx)
    (checked : Level1.Appeal.checkForest ctx input.children = true) :
    ∃ proof, trace.compile ctx input.children = some proof ∧ input.lower ctx = some proof ∧
      Level1.level.Accepts ctx proof input.conclusion := by
  obtain ⟨_, _, traceGuard, root, ordered⟩ := (compile_trace_guard_iff input ctx trace payload).mp guard
  obtain ⟨proof, found, accepted⟩ := compile_accepted traceGuard arities facts (checked_of_mem checked)
    (fun f mem => by rw [ordered]; exact (mem_keepLast f _).mpr mem)
  rw [← root] at accepted
  obtain ⟨tree, claim⟩ := Level1.accepts_iff.mp accepted
  exact ⟨proof, found, by simp [RuleAppeal.lower, RuleAppeal.candidate, checked, guard, payload,
    found, tree, claim], accepted⟩

end Silmaril.Milawa.Level8.Proofs
