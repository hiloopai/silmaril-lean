module

public import Silmaril.Logic.Milawa.Level9.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Thms

public section

namespace Silmaril.Milawa.Level9.Proofs

open ClauseRewrite
open Level1 (Appeal)

private theorem compile_ordered {ctx : Context} {enabled : Bool} {original result done : List Term}
    {steps : List Transition} {goal residual : Formula} {proof : Appeal}
    (wf : original.all (termAtbl ctx) = true)
    (rewritten : original.mapM (m := Option) (variableBeta enabled) = some result)
    (chain : RewindChain ctx (stateGoal original done) steps (some goal))
    (residualEq : stateGoal result done = some residual)
    (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (premise : Level1.level.Accepts ctx proof residual) :
    ∃ witness, compile proof original result done steps = some witness ∧
      Level1.level.Accepts ctx witness goal := by
  induction original generalizing result done steps residual proof with
  | nil =>
    simp at rewritten
    subst result
    rw [residualEq] at chain
    exact rewindSteps_ok fact chain premise
  | cons lhs original ih =>
    have wfParts := Bool.and_eq_true_iff.mp wf
    cases first : variableBeta enabled lhs with
    | none => simp [List.mapM_cons, first] at rewritten
    | some rhs =>
      cases rest : original.mapM (m := Option) (variableBeta enabled) with
      | none => simp [List.mapM_cons, first, rest] at rewritten
      | some todo =>
        simp [List.mapM_cons, first, rest] at rewritten
        subst result
        let step : Transition := ⟨lhs, rhs, ⟨original, done⟩⟩
        have newChain : RewindChain ctx (stateGoal original (rhs :: done))
            (step :: steps) (some goal) :=
          .cons (stateGoal_next rhs original done) (variableBeta_ok wfParts.1 first) chain
        have hroot : originalGoal rhs ⟨todo, done⟩ = residual := Option.some.inj residualEq
        rw [← hroot] at premise
        exact ih wfParts.2 rest newChain (stateGoal_next rhs todo done) (advance_ok premise)

theorem compile_rewrite {ctx : Context} {world : World} {theoryName : String}
    {original result : List Term} {residual goal : Formula} {proof : Appeal}
    (wf : original.all (termAtbl ctx) = true)
    (recomputed : rewrite world theoryName original = some result)
    (resultGoal : clause result = some residual) (root : clause original = some goal)
    (fact : substituteIntoNotPequal ∈ ctx.theorems)
    (premise : Level1.level.Accepts ctx proof residual) :
    ∃ witness, compile proof original result [] [] = some witness ∧
      Level1.level.Accepts ctx witness goal := by
  apply compile_ordered wf recomputed _ _ fact premise
  · rw [stateGoal_start, root]
    exact .nil _
  · rwa [stateGoal_start]

theorem accepts_iff {ctx : Context} {worlds : List World} {input : RuleAppeal} {f : Formula} :
    (ruleLevel worlds).Accepts ctx input f ↔ f = input.conclusion ∧
      Appeal.checkForest ctx input.children = true ∧
      ∃ witness, input.candidate ctx worlds = some witness ∧ Level1.level.Accepts ctx witness f :=
  checkedResult_iff

private theorem sourceResidual_spec {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {child : Appeal} (source : input.sourceResidual ctx worlds = some child) :
    ∃ world residual, input.children = [child] ∧ input.original.all (termAtbl ctx) = true ∧
      clause input.original = some input.conclusion ∧ clause input.result = some residual ∧
      child.claim = residual ∧ rewrite world input.theoryName input.original = some input.result := by
  unfold RuleAppeal.sourceResidual at source
  split at source
  · contradiction
  cases worldEq : World.resolve ctx input.worldIndex worlds with
  | none => simp [worldEq] at source
  | some world =>
    cases rootEq : clause input.original with
    | none => simp [worldEq, rootEq] at source
    | some goal =>
      cases residualEq : clause input.result with
      | none => simp [worldEq, rootEq, residualEq] at source
      | some residual =>
        simp only [worldEq, rootEq, residualEq] at source
        split at source
        next given children =>
          simp at source
          rcases source with ⟨⟨⟨⟨wf, rootClaim⟩, claim⟩, recomputed⟩, rfl⟩
          exact ⟨world, residual, children, List.all_eq_true.mpr wf, congrArg some rootClaim.symm, rfl, claim, recomputed⟩
        next => contradiction

theorem sourceResidual_child {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {child : Appeal} (source : input.sourceResidual ctx worlds = some child) :
    input.children = [child] ∧ clause input.result = some child.claim := by
  obtain ⟨_, _, children, _, _, result, claim, _⟩ := sourceResidual_spec source
  exact ⟨children, by rwa [claim]⟩

theorem accepts_of_sourceGuard {ctx : Context} {worlds : List World} {input : RuleAppeal}
    (source : input.sourceGuard ctx worlds = true)
    (children : Appeal.checkForest ctx input.children = true)
    (fact : substituteIntoNotPequal ∈ ctx.theorems) :
    (ruleLevel worlds).Accepts ctx input input.conclusion := by
  cases found : input.sourceResidual ctx worlds with
  | none => simp [RuleAppeal.sourceGuard, found] at source
  | some child =>
    obtain ⟨world, residual, exactChildren, wf, root, result, claim, recomputed⟩ :=
      sourceResidual_spec found
    have childOk : child.checkTree ctx = true := by
      simpa [exactChildren, Appeal.checkForest] using children
    obtain ⟨witness, generated, checked⟩ := compile_rewrite wf recomputed result root fact
      (Level1.accepts_iff.mpr ⟨childOk, claim⟩)
    exact accepts_iff.mpr ⟨rfl, children, witness, by simpa [RuleAppeal.candidate, found] using generated, checked⟩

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
  cases source : input.sourceResidual ctx worlds with
  | none => simp [RuleAppeal.candidate, source] at generated
  | some _ => simp [RuleAppeal.sourceGuard, source]

end Silmaril.Milawa.Level9.Proofs
