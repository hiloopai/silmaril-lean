module

public import Silmaril.Logic.Milawa.Level8.Witness.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
public import Silmaril.Logic.Milawa.RulePremises.Thms
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

public section

namespace Silmaril.Milawa.Level8.Proofs

private theorem betaMatches_iff (lhs rhs : Term) :
    betaMatches lhs rhs = true ↔ ∃ formals body actuals,
      lhs = .lambda formals body actuals ∧ body.substitute (formals.zip actuals.toList) = rhs := by
  cases lhs <;> simp [betaMatches]
  case lambda formals body actuals =>
    constructor
    · intro matchRhs
      exact ⟨formals, body, actuals, ⟨rfl, rfl, rfl⟩, matchRhs⟩
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, matchRhs⟩
      exact matchRhs

theorem trace_methodOk_iff (trace : Trace) : trace.methodOk = true ↔ trace.LeafMethod := by
  by_cases fail : trace.method = "FAIL"
  · simp [Trace.methodOk, Trace.LeafMethod, fail]
  · by_cases beta : trace.method = "BETA-REDUCTION"
    · simp [Trace.methodOk, Trace.LeafMethod, beta, betaMatches_iff]
    · by_cases force : trace.method = "FORCE" <;> simp [Trace.methodOk, Trace.LeafMethod, fail, beta, force]

theorem trace_guard_iff (trace : Trace) (ctx : Context) :
    trace.guard ctx = true ↔
      trace.box.atbl ctx = true ∧ termAtbl ctx trace.lhs = true ∧ termAtbl ctx trace.rhs = true ∧
      trace.subtraces = [] ∧ trace.extras = .nil ∧ trace.LeafMethod := by
  simp [Trace.guard, TraceHeader.atbl, trace_methodOk_iff, and_assoc]

theorem negative_iff_guard_iff (trace : Eqtrace) (ctx : Context) (box : Hypbox) :
    trace.guard ctx box = true ↔ trace.method = "NEGATIVE-IFF" ∧ trace.iffp = true ∧
      trace.subtraces = [] ∧ trace.lhs = nilTerm ∧ trace.rhs = truthTerm ∧
      ∃ nhyp ∈ box.left ++ box.right, negativeNil nhyp = true := by
  have subtracesEmpty : trace.subtraces.isEmpty = true ↔ trace.subtraces = [] := by
    cases trace.subtraces <;> simp
  simp only [Eqtrace.guard, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, subtracesEmpty,
    List.any_eq_true, List.mem_append]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨method, iffp⟩, subtraces⟩, lhs⟩, rhs⟩, _⟩, _⟩, found⟩
    refine ⟨method, iffp, subtraces, lhs, rhs, ?_⟩
    rcases found with ⟨t, mem, yes⟩ | ⟨t, mem, yes⟩
    · exact ⟨t, .inl mem, yes⟩
    · exact ⟨t, .inr mem, yes⟩
  · rintro ⟨method, iffp, subtraces, lhs, rhs, t, mem, yes⟩
    refine ⟨⟨⟨⟨⟨⟨⟨method, iffp⟩, subtraces⟩, lhs⟩, rhs⟩, ?_⟩, ?_⟩, ?_⟩
    · simp [lhs, nilTerm, termAtbl, Term.wellFormed]
    · simp [rhs, truthTerm, termAtbl, Term.wellFormed]
    · exact mem.elim (fun h => .inl ⟨t, h, yes⟩) (fun h => .inr ⟨t, h, yes⟩)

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

end Silmaril.Milawa.Level8.Proofs
