module

public import Silmaril.Logic.Milawa.Level10.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Thms

public section

namespace Silmaril.Milawa.Level10.Proofs

open ClauseRewrite
open Level1 (Appeal)

private theorem takeStep_ok {ctx : Context} {betaMode : String} {rlimit : Nat}
    {lhs : Term} {box : Hypbox} {step : Step} (wf : termAtbl ctx lhs = true)
    (taken : takeStep betaMode rlimit lhs box = some step) :
    step.lhs = lhs ∧ step.box = box ∧ step.toTransition.BetaEvidence ctx := by
  unfold takeStep at taken
  cases hr : variableBeta (betaMode != "NIL") lhs with
  | none => simp [hr] at taken
  | some rhs =>
    cases ht : traceFor betaMode rlimit lhs rhs box with
    | none => simp [hr, ht] at taken
    | some trace =>
      simp [hr, ht] at taken
      subst step
      exact ⟨rfl, rfl, variableBeta_ok wf hr⟩

private theorem takeStep_chain {ctx : Context} {betaMode : String} {rlimit : Nat}
    {lhs : Term} {todo done : List Term} {prior : List Step} {step : Step} {goal : Option Formula}
    (wf : termAtbl ctx lhs = true)
    (taken : takeStep betaMode rlimit lhs ⟨todo, done⟩ = some step)
    (chain : RewindChain ctx (stateGoal (lhs :: todo) done) (prior.map Step.toTransition) goal) :
    RewindChain ctx (stateGoal todo (step.rhs :: done))
      ((step :: prior).map Step.toTransition) goal := by
  obtain ⟨headEq, boxEq, evidence⟩ := takeStep_ok wf taken
  apply RewindChain.cons
  · rw [stateGoal_next]
    exact congrArg (fun box => some (resultGoal step.rhs box)) boxEq.symm
  · exact evidence
  · simpa only [stateGoal, headEq, boxEq] using chain

private theorem scan_chain {ctx : Context} {betaMode : String} {rlimit : Nat}
    {todo done prime : List Term} {steps computed : List Step} {goal : Option Formula}
    (wf : todo.all (termAtbl ctx) = true)
    (chain : RewindChain ctx (stateGoal todo done) (steps.map Step.toTransition) goal)
    (scanned : scan (takeStep betaMode rlimit) todo done steps = some (prime, computed)) :
    RewindChain ctx (clause prime) (computed.map Step.toTransition) goal := by
  induction todo generalizing done steps with
  | nil =>
    simp only [scan, Option.some.injEq, Prod.mk.injEq] at scanned
    rcases scanned with ⟨rfl, rfl⟩
    exact chain
  | cons lhs todo ih =>
    have wfParts := Bool.and_eq_true_iff.mp wf
    cases taken : takeStep betaMode rlimit lhs ⟨todo, done⟩ with
    | none => simp [scan, taken] at scanned
    | some step =>
      exact ih wfParts.2 (takeStep_chain wfParts.1 taken chain)
        (by simpa [scan, taken] using scanned)

private theorem truth_chain_acc {ctx : Context} {world : World}
    {todo done : List Term} {prior previous : List Step} {box : Hypbox} {goal : Option Formula}
    (wf : todo.all (termAtbl ctx) = true)
    (chain : RewindChain ctx (stateGoal todo done) (prior.map Step.toTransition) goal)
    (scanned : scanToTruth world todo done prior = some (.truth box previous)) :
    RewindChain ctx (some (originalGoal trueTerm box)) (previous.map Step.toTransition) goal := by
  induction todo generalizing done prior with
  | nil => contradiction
  | cons lhs todo ih =>
    by_cases terminal : lhs = trueTerm
    · subst lhs
      simp [scanToTruth] at scanned
      obtain ⟨rfl, rfl⟩ := scanned
      exact chain
    · have wfParts := Bool.and_eq_true_iff.mp wf
      cases taken : takeStep world.betamode world.rlimit lhs ⟨todo, done⟩ with
      | none => simp [scanToTruth, terminal, taken] at scanned
      | some step =>
        exact ih wfParts.2 (takeStep_chain wfParts.1 taken chain)
          (by simpa [scanToTruth, terminal, taken] using scanned)

theorem truth_chain {ctx : Context} {world : World} {original : List Term}
    {box : Hypbox} {prior : List Step}
    (wf : original.all (termAtbl ctx) = true)
    (computed : scanToTruth world original [] [] = some (.truth box prior)) :
    RewindChain ctx (some (originalGoal trueTerm box)) (prior.map Step.toTransition)
      (clause original) := by
  apply truth_chain_acc wf _ computed
  rw [stateGoal_start]
  exact .nil _

theorem rewrite_chain {ctx : Context} {world : World} {theoryName : String}
    {original prime : List Term} {steps : List Step}
    (wf : original.all (termAtbl ctx) = true)
    (recomputed : rewrite world theoryName original = some (prime, steps)) :
    RewindChain ctx (clause prime) (steps.map Step.toTransition) (clause original) := by
  unfold rewrite at recomputed
  split at recomputed
  · apply scan_chain wf _ recomputed
    rw [stateGoal_start]
    exact .nil _
  · contradiction

theorem compile_rewrite {ctx : Context} {world : World} {theoryName : String}
    {original prime : List Term} {steps : List Step} {residual goal : Formula} {proof : Appeal}
    (wf : original.all (termAtbl ctx) = true)
    (recomputed : rewrite world theoryName original = some (prime, steps))
    (primeGoal : clause prime = some residual) (root : clause original = some goal)
    (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (premise : Level1.level.Accepts ctx proof residual) :
    ∃ witness, rewindSteps proof (steps.map Step.toTransition) = some witness ∧
      Level1.level.Accepts ctx witness goal := by
  have chain := rewrite_chain wf recomputed
  rw [primeGoal, root] at chain
  exact rewindSteps_ok fact chain premise

theorem sourceSpecial_ordered {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {computed : SpecialPlan} (source : input.sourceSpecial ctx worlds = some computed) :
    input.plan.fields.prime = computed.prime ∧
    input.plan.fields.forced = computed.premises.forced ∧
    input.children.map Appeal.claim = computed.premises.formulas := by
  unfold RuleAppeal.sourceSpecial at source
  split at source
  · contradiction
  cases selected : World.resolve ctx input.worldIndex worlds with
  | none => simp [selected] at source
  | some world =>
    cases root : clause input.plan.fields.original with
    | none => simp [selected, root] at source
    | some claim =>
      cases plan : specialPlan world input.plan.fields.theoryName input.plan.fields.original with
      | none => simp [selected, root, plan] at source
      | some result =>
        simp [selected, root, plan] at source
        obtain ⟨checks, rfl⟩ := source
        obtain ⟨⟨⟨⟨⟨_, prime⟩, forced⟩, _⟩, _⟩, children⟩ := checks
        exact ⟨prime, forced, children⟩

theorem accepts_iff {ctx : Context} {worlds : List World} {input : RuleAppeal} {f : Formula} :
    (ruleLevel worlds).Accepts ctx input f ↔ f = input.conclusion ∧
      Appeal.checkForest ctx input.children = true ∧
      ∃ witness, input.candidate ctx worlds = some witness ∧ Level1.level.Accepts ctx witness f :=
  checkedResult_iff

private theorem sourceSteps_spec {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {steps : List Step} (source : input.sourceSteps ctx worlds = some steps) :
    let fields := input.plan.fields
    ∃ world, fields.original.all (termAtbl ctx) = true ∧
      clause fields.original = some input.conclusion ∧
      rewrite world fields.theoryName fields.original = some (fields.prime, steps) ∧
      fields.forced = [] ∧ input.children.map Appeal.claim = orderedPremises fields.prime [] := by
  unfold RuleAppeal.sourceSteps at source
  split at source
  · contradiction
  cases worldEq : World.resolve ctx input.worldIndex worlds with
  | none => simp [worldEq] at source
  | some world =>
    cases rootEq : clause input.plan.fields.original with
    | none => simp [worldEq, rootEq] at source
    | some goal =>
      cases recomputed : rewrite world input.plan.fields.theoryName input.plan.fields.original with
      | none => simp [worldEq, rootEq, recomputed] at source
      | some data =>
        obtain ⟨prime, record⟩ := data
        simp [worldEq, rootEq, recomputed] at source
        rcases source with ⟨⟨⟨⟨⟨⟨wf, primeEq⟩, empty⟩, _⟩, rootClaim⟩, claims⟩, rfl⟩
        exact ⟨world, List.all_eq_true.mpr wf, rootEq.trans (congrArg some rootClaim.symm), by simpa [primeEq] using recomputed, empty,
          by simpa [empty] using claims⟩

private theorem rewrite_prime_nonempty {world : World} {theoryName : String}
    {original prime : List Term} {steps : List Step} (orig : original ≠ [])
    (rewritten : rewrite world theoryName original = some (prime, steps)) : prime ≠ [] := by
  have scan_nonempty (makeStep : Term → Hypbox → Option Step)
      (todo done : List Term) (acc : List Step) (nonempty : done ≠ []) :
      ∀ {prime : List Term} {steps : List Step},
        scan makeStep todo done acc = some (prime, steps) → prime ≠ [] := by
    induction todo generalizing done acc with
    | nil =>
      intro prime steps scanned empty
      subst prime
      simp [scan] at scanned
      exact nonempty scanned.1
    | cons lhs todo ih =>
      intro prime steps scanned
      cases taken : makeStep lhs ⟨todo, done⟩ with
      | none => simp [scan, taken] at scanned
      | some step =>
        exact ih (step.rhs :: done) (step :: acc) (by simp)
          (by simpa [scan, taken] using scanned)
  unfold rewrite at rewritten
  split at rewritten
  · cases original with
    | nil => contradiction
    | cons lhs todo =>
      cases taken : takeStep world.betamode world.rlimit lhs ⟨todo, []⟩ with
      | none => simp [scan, taken] at rewritten
      | some step =>
        exact scan_nonempty _ todo [step.rhs] [step] (by simp)
          (by simpa [scan, taken] using rewritten)
  · contradiction

theorem accepts_of_sourceOpenGuard {ctx : Context} {worlds : List World} {input : RuleAppeal}
    (source : input.sourceOpenGuard ctx worlds = true)
    (childrenOk : Appeal.checkForest ctx input.children = true)
    (fact : substituteIntoNotPequal ∈ ctx.theorems) :
    (ruleLevel worlds).Accepts ctx input input.conclusion := by
  cases found : input.sourceSteps ctx worlds with
  | none => simp [RuleAppeal.sourceOpenGuard, found] at source
  | some steps =>
    obtain ⟨world, wf, root, recomputed, _, claims⟩ := sourceSteps_spec found
    have nonempty := rewrite_prime_nonempty (by
      intro empty
      simp [empty, clause] at root) recomputed
    cases primeEq : input.plan.fields.prime with
    | nil => exact False.elim (nonempty primeEq)
    | cons first rest =>
      let residual := Level1.disjoin (literal first) (rest.map literal)
      have result : clause input.plan.fields.prime = some residual := by simp [primeEq, clause, residual]
      have exactClaims : input.children.map Appeal.claim = [residual] := by
        simpa [orderedPremises, PlanPremises.formulas, result] using claims
      cases hc : input.children with
      | nil => simp [hc] at exactClaims
      | cons child remaining =>
        have claim : child.claim = residual := by
          rw [hc] at exactClaims
          exact (List.cons.inj exactClaims).1
        have checkedChild : child.checkTree ctx = true := by
          have h := childrenOk
          rw [hc] at h
          exact (Bool.and_eq_true_iff.mp h).1
        obtain ⟨witness, generated, checked⟩ := compile_rewrite wf recomputed result root fact
          (Level1.accepts_iff.mpr ⟨checkedChild, claim⟩)
        exact accepts_iff.mpr ⟨rfl, childrenOk, witness, by
          have openProof : input.openCandidate ctx worlds = some witness := by
            simpa [RuleAppeal.openCandidate, found, hc] using generated
          simp [RuleAppeal.candidate, openProof], checked⟩

def refines (worlds : List World) : (ruleLevel worlds).Refines Level1.level := by
  refine ⟨fun ctx input => input.lower ctx worlds, ?_⟩
  intro ctx input f accepted
  obtain ⟨rfl, childrenOk, witness, generated, witnessOk⟩ := accepts_iff.mp accepted
  have lowered := checkWitness_iff.mpr ⟨rfl, childrenOk, witnessOk⟩
  exact ⟨witness, by simpa [RuleAppeal.lower, generated] using lowered, witnessOk⟩

theorem source_guard_of_accepts {ctx : Context} {worlds : List World}
    {input : RuleAppeal} {f : Formula} (accepted : (ruleLevel worlds).Accepts ctx input f) :
    input.sourceGuard ctx worlds = true ∧ f = input.conclusion := by
  obtain ⟨rootEq, _, witness, generated, _⟩ := accepts_iff.mp accepted
  refine ⟨?_, rootEq⟩
  cases openProof : input.openCandidate ctx worlds with
  | none =>
    cases source : input.sourceSpecial ctx worlds with
    | none =>
      simp [RuleAppeal.candidate, openProof, RuleAppeal.specialCandidate, source] at generated
    | some _ => simp [RuleAppeal.sourceGuard, source]
  | some _ =>
    cases source : input.sourceSteps ctx worlds with
    | none => simp [RuleAppeal.openCandidate, source] at openProof
    | some _ => simp [RuleAppeal.sourceGuard, RuleAppeal.sourceOpenGuard, source]

end Silmaril.Milawa.Level10.Proofs
