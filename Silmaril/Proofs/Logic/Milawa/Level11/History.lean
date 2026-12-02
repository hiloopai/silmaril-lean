module

public import Silmaril.Logic.Milawa.Level11.Thms
import Silmaril.Logic.Milawa.Level11.Distribute.Thms

public section

namespace Silmaril.Milawa.Level11.Proofs

open Level1 (Appeal)

private theorem Skeleton.currentOk {ctx : Context} {skeleton : Skeleton}
    (source : skeleton.sourceOk ctx = true) : goalsOk ctx skeleton.goals = true := by
  cases skeleton with
  | original _ => exact source
  | step _ _ _ => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp source).1).1

private theorem cleanupSubsumed_complete {ctx : Context} {old current : Goals}
    (oldOk : goalsOk ctx old = true) (currentOk : goalsOk ctx current = true)
    (covered : subsumed old current = true) (input : GoalVector ctx current) :
    ∃ output : GoalVector ctx old,
      compileCleanupSubsumed ctx old current input.proofs = some output.proofs := by
  obtain ⟨vector, checked, _⟩ := GoalVector.check_complete input.matchesGoals_eq input.checked
  let output := GoalVector.reconstruct old oldOk fun clause present =>
    let sub := vector.findSubclause clause.terms current currentOk (subsumed_cover covered present)
    sub.clause.weaken clause sub.subset sub.proof
  exact ⟨output, by simp [compileCleanupSubsumed, oldOk, currentOk, covered, checked, output]⟩

theorem compileStep_complete {ctx : Context} (env : CompilerEnvironment ctx)
    {tactic : Tactic} {old current : Goals}
    (oldOk : goalsOk ctx old = true) (currentOk : goalsOk ctx current = true)
    (source : tactic.sourceStepOk ctx old current = true)
    (bridge : tactic.bridgeOk ctx old current = true) (input : GoalVector ctx current) :
    ∃ output : GoalVector ctx old,
      tactic.compileStep ctx (some env) old current input.proofs = some output.proofs := by
  have ordered : goalFormulas current = some (input.proofs.map Appeal.claim) :=
    beq_iff_eq.mp input.matchesGoals_eq
  cases tactic with
  | world step =>
    obtain ⟨output, exactProofs⟩ := worldStep_complete source input
    exact ⟨output, by simp [Tactic.compileStep, exactProofs]⟩
  | cleanup =>
    by_cases envOk : Bridge.cleanupEnvOk ctx = true
    · obtain ⟨output, compiled⟩ := compileCleanup_complete oldOk currentOk source envOk input
      exact ⟨output, by simp [Tactic.compileStep, compiled]⟩
    · have covered : subsumed old current = true :=
        (Bool.or_eq_true_iff.mp bridge).resolve_left envOk
      obtain ⟨output, compiled⟩ := cleanupSubsumed_complete oldOk currentOk covered input
      exact ⟨output, by simp [Tactic.compileStep, compileCleanup, envOk, compiled]⟩
  | use extra =>
    exact compileUse_complete oldOk source bridge input
  | generalizeFirst expr name =>
    obtain ⟨output, ⟨first, rest, inputEq, outputEq⟩, _⟩ := generalizeFirst_complete oldOk source input
    exact ⟨output, by simp [Tactic.compileStep, inputEq, outputEq]⟩
  | generalizeAll expr name =>
    obtain ⟨output, outputEq⟩ := generalizeAll_complete oldOk source input
    exact ⟨output, by simp [Tactic.compileStep, outputEq]⟩
  | induct extras =>
    obtain ⟨prior, compiled⟩ := Induct.compileStepWith_complete env.induct source ordered input.checked
    obtain ⟨_, goals, checked⟩ := Induct.compileStepWith_checked compiled
    exact ⟨⟨prior, beq_iff_eq.mpr goals, checked⟩, compiled⟩
  | fertilize extras =>
    obtain ⟨prior, compiled⟩ := Fertilize.compileStepWith_complete env.fertilize source ordered input.checked
    obtain ⟨_, goals, checked, _⟩ := Fertilize.compileStepWith_checked compiled
    exact ⟨⟨prior, beq_iff_eq.mpr goals, checked⟩, compiled⟩
  | conditionalEqsubst variant extras =>
    obtain ⟨prior, compiled⟩ :=
      ConditionalEqsubst.compileStepWith_complete env.conditionalEqsubst source ordered input.checked
    obtain ⟨_, goals, checked, _⟩ := ConditionalEqsubst.compileStepWith_checked compiled
    exact ⟨⟨prior, beq_iff_eq.mpr goals, checked⟩, compiled⟩
  | elim variant names =>
    obtain ⟨prior, compiled⟩ := Elim.compileStepWith_complete env.elim source ordered input.checked
    obtain ⟨_, goals, checked, _⟩ := Elim.compileStepWith_checked compiled
    exact ⟨⟨prior, beq_iff_eq.mpr goals, checked⟩, compiled⟩
  | distributeAll =>
    let oldSpines := Distribute.ofGoals old
    let currentSpines := Distribute.ofGoals current
    have matched : matchesGoals (Distribute.terms currentSpines) input.proofs = true := by
      simpa [currentSpines] using input.matchesGoals_eq
    obtain ⟨children, accepted, _⟩ := GoalVector.check_complete matched input.checked
    obtain ⟨out, compiled⟩ := Distribute.compileStepWith_complete env.fertilize source
      (by simpa [oldSpines] using oldOk) (by simpa [currentSpines] using currentOk) children
    let output : GoalVector ctx old :=
      ⟨out.proofs, by simpa [oldSpines] using out.matchesGoals_eq, out.checked⟩
    exact ⟨output, by simp [Tactic.compileStep, currentSpines, accepted, compiled, output]⟩

theorem compileHistory_complete {ctx : Context} (env : CompilerEnvironment ctx)
    {skeleton : Skeleton} (source : skeleton.sourceOk ctx = true)
    (bridges : skeleton.bridgeOk ctx = true) (input : GoalVector ctx skeleton.goals) :
    ∃ output : GoalVector ctx skeleton.originalGoals,
      skeleton.compileHistory ctx (some env) input.proofs = some output.proofs := by
  induction skeleton with
  | original goals => exact ⟨input, rfl⟩
  | step current tactic history ih =>
    obtain ⟨headOk, historyOk⟩ := Bool.and_eq_true_iff.mp source
    obtain ⟨currentOk, stepOk⟩ := Bool.and_eq_true_iff.mp headOk
    obtain ⟨stepBridge, historyBridges⟩ := Bool.and_eq_true_iff.mp bridges
    obtain ⟨prior, step⟩ := compileStep_complete env (Skeleton.currentOk historyOk)
      currentOk stepOk stepBridge input
    obtain ⟨output, compiled⟩ := ih historyOk historyBridges prior
    exact ⟨output, by simp [Skeleton.compileHistory, step, prior.matchesGoals_eq, compiled]⟩

theorem compileCore_complete {ctx : Context} (env : CompilerEnvironment ctx) {input : Input}
    (source : input.sourceOk ctx = true) (bridges : input.skeleton.bridgeOk ctx = true)
    (checked : Appeal.checkForest ctx input.children = true) :
    ∃ proof, compileCore ctx (some env) input = some proof := by
  obtain ⟨_, localOk⟩ := Bool.and_eq_true_iff.mp source
  obtain ⟨_, historyOk, ⟨claims, original, member⟩, ordered⟩ := sourceAccepts_iff.mp localOk
  let children : GoalVector ctx input.skeleton.goals := ⟨input.children, beq_iff_eq.mpr ordered, checked⟩
  obtain ⟨output, compiled⟩ := compileHistory_complete env historyOk bridges children
  have goals : goalFormulas input.skeleton.originalGoals = some (output.proofs.map Appeal.claim) :=
    beq_iff_eq.mp output.matchesGoals_eq
  rw [original, Option.some.injEq] at goals
  rw [goals, List.mem_map] at member
  obtain ⟨proof, present, claim⟩ := member
  have found : (output.proofs.find? (fun p => p.claim == input.claim)).isSome :=
    List.find?_isSome.mpr ⟨proof, present, beq_iff_eq.mpr claim⟩
  obtain ⟨root, rootEq⟩ := Option.isSome_iff_exists.mp found
  change input.skeleton.compileHistory ctx (some env) input.children = some output.proofs at compiled
  exact ⟨root, by simp [compileCore, source, checked, compiled, output.checked, rootEq]⟩

end Silmaril.Milawa.Level11.Proofs
