module

public import Silmaril.Logic.Milawa.Level9.Typed.Defs
public import Silmaril.Logic.Milawa.Level9.Thms
public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Thms

public section

namespace Silmaril.Milawa.Level9.Typed.Proofs

open ClauseRewrite
open Level1 (Appeal)

private theorem slowTrace_unforced {world : World} {term : Term} {trace : Level8.Trace}
    (computed : slowTrace world term = some trace) : trace.forced = [] := by
  unfold slowTrace at computed
  cases rhs : variableBeta (world.urwn != 0 && world.betamode != "NIL") term with
  | none => simp [rhs] at computed
  | some result =>
    simp only [rhs, Option.bind_eq_bind, Option.bind_some] at computed
    split at computed
    · cases computed
      rfl
    · split at computed
      next =>
        split at computed <;> (cases computed; rfl)
      next =>
        cases computed
        rfl

theorem slowTrace_witness {world : World} {term : Term} {trace : Level8.Trace} {ctx : Context}
    (computed : slowTrace world term = some trace)
    (guard : trace.guard ctx = true) (arity : Level8.TraceArities ctx)
    (facts : trace.contextFacts ctx) :
    ∃ proof, trace.compile ctx [] = some proof ∧ Level1.level.Accepts ctx proof trace.formula :=
  trace.compile_accepted guard arity facts (by simp) (by simp [slowTrace_unforced computed])

private theorem reverseResidual_acc {ctx : Context} {todo done : List Term}
    {proof : Appeal} {initial : Formula}
    (source : stateGoal todo done = some initial) (checked : Level1.level.Accepts ctx proof initial) :
    ∃ goal, clause (todo.reverse ++ done) = some goal ∧
      Level1.level.Accepts ctx (reverseResidual proof todo done) goal := by
  induction todo generalizing done proof initial with
  | nil => exact ⟨initial, source, checked⟩
  | cons lhs todo ih =>
    have shaped : originalGoal lhs ⟨todo, done⟩ = initial := Option.some.inj source
    have next := advance_ok (show Level1.level.Accepts ctx proof (originalGoal lhs ⟨todo, done⟩)
      from shaped.symm ▸ checked)
    obtain ⟨goal, reordered, accepted⟩ := ih (stateGoal_next lhs todo done) next
    exact ⟨goal, by simpa [List.reverse_cons, List.append_assoc] using reordered, accepted⟩

theorem reverseResidual_ok {ctx : Context} {forward : List Term}
    {proof : Appeal} {initial : Formula}
    (source : clause forward = some initial) (checked : Level1.level.Accepts ctx proof initial) :
    ∃ goal, clause forward.reverse = some goal ∧
      Level1.level.Accepts ctx (reverseResidual proof forward []) goal := by
  have initialState := (stateGoal_start forward).trans source
  simpa using reverseResidual_acc initialState checked

private theorem prepare_child {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {plan : Prepared} (prepared : prepare ctx worlds input = some plan) :
    input.sourceResidual ctx worlds = some plan.residual := by
  cases source : input.sourceResidual ctx worlds with
  | none => simp [prepare, source] at prepared
  | some residual =>
    cases worldEq : World.resolve ctx input.worldIndex worlds with
    | none => simp [prepare, source, worldEq] at prepared
    | some world =>
      cases traceEq : input.original.mapM (slowTrace world) with
      | none => simp [prepare, source, worldEq, traceEq] at prepared
      | some traces =>
        cases stepsEq : OrderedRewrite.Batch.ofList (forwardSteps traces [] []) with
        | none => simp [prepare, source, worldEq, traceEq, stepsEq] at prepared
        | some steps =>
          simp [prepare, source, worldEq, traceEq, stepsEq] at prepared
          cases prepared
          rfl

theorem build_of_guard {ctx : Context} {worlds : List World} {input : RuleAppeal}
    {plan : Prepared} (prepared : prepare ctx worlds input = some plan)
    (guard : linkedGuard ctx worlds input = true)
    (arity : Level8.TraceArities ctx) (facts : plan.steps.rewriteFacts ctx)
    (checked : Appeal.checkForest ctx input.children = true) :
    ∃ witness, build ctx worlds input = some witness ∧
      Level1.level.Accepts ctx witness input.conclusion := by
  have linked : plan.guard ctx input = true := by
    simpa [linkedGuard, prepared] using guard
  have fields := linked
  simp only [Prepared.guard, Bool.and_eq_true, beq_iff_eq] at fields
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, root⟩, source⟩ := fields
  have ⟨children, forward⟩ := sourceResidual_child (prepare_child prepared)
  have childOk : plan.residual.checkTree ctx = true := by
    simpa [children, Appeal.checkForest] using checked
  obtain ⟨_, _, reordered⟩ := reverseResidual_ok forward
    (Level1.accepts_iff.mpr ⟨childOk, rfl⟩)
  have permuted : Appeal.checkForest ctx (plan.children input) = true := by
    have good := (Level1.accepts_iff.mp reordered).1
    simp [Prepared.children, Appeal.checkForest, good]
  obtain ⟨witness, built, accepted⟩ := plan.steps.build_of_guard source arity facts permuted
  exact ⟨witness, by simp [build, prepared, linked, built], by rwa [← root]⟩

end Silmaril.Milawa.Level9.Typed.Proofs
