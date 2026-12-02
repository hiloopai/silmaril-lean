module

public import Silmaril.Logic.Milawa.Level8.Mixed.Defs
import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.Mixed.Context
import all Silmaril.Logic.Milawa.Defs
import all Silmaril.Logic.Milawa.Level1.Defs
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

public section

namespace Silmaril.Milawa.Level8.Mixed.Proofs

open ClauseRules

theorem compileTraceGuard_eq (ctx : Context) (claim : Formula) (children : List Level1.Appeal)
    (trace : Trace) :
    compileTraceGuard ctx claim (children.map Level1.Appeal.claim) trace =
      (RuleAppeal.mk "RW.COMPILE-TRACE" claim children (.compileTrace trace)).sourceGuard ctx := by
  simp [compileTraceGuard, RuleAppeal.sourceGuard, Payload.method, Bool.and_assoc]

theorem compileCcstepsGuard_eq (ctx : Context) (claim : Formula)
    (children : List Level1.Appeal) (steps : List CcStep) :
    compileCcstepsGuard ctx claim (children.map Level1.Appeal.claim) steps =
      (RuleAppeal.mk "RW.CCSTEP-LIST-BLDR" claim children (.ccsteps steps)).sourceGuard ctx := by
  cases steps <;>
    simp [compileCcstepsGuard, RuleAppeal.sourceGuard, Payload.method, Bool.and_assoc]

theorem source_step_inputs {ctx : Context} {defs : List Definition}
    (ready : Wrapper.SourceContext ctx) {method : Level1.Method} {claim : Formula}
    {children : List Formula} {extras : Extras}
    (guard : sourceStep ctx defs method claim children extras = true) :
    inputsOk (localContext ctx defs) extras = true := by
  have localReady := localSourceContext ready defs
  unfold sourceStep Wrapper.step at guard
  split at guard
  · cases extras with
    | ccstepList steps =>
      cases steps with
      | nil => contradiction
      | cons first rest =>
        change compileCcstepsGuard (localContext ctx defs) claim children (first :: rest) = true at guard
        simp only [compileCcstepsGuard, Bool.and_eq_true] at guard
        apply List.all_eq_true.mpr
        intro step member
        rcases List.mem_cons.mp member with rfl | member
        · exact ccstep_inputs_of_guard localReady guard.1.1.1.1.2
        · exact ccstep_inputs_of_guard localReady (List.all_eq_true.mp guard.1.1.1.2 step member)
    | _ => contradiction
  · cases extras with
    | compileTrace trace =>
      change compileTraceGuard (localContext ctx defs) claim children trace = true at guard
      simp only [compileTraceGuard, Bool.and_eq_true] at guard
      exact trace_inputs_of_guard localReady trace guard.1.1.2
    | _ => contradiction
  · cases extras with
    | inherited _ => rfl
    | _ => contradiction

private theorem level1Step_local (ctx : Context) (defs : List Definition)
    (method : Level1.Method) (claim : Formula) (children : List Formula) (extras : Level1.Extras) :
    Level1.step (localContext ctx defs) method claim children extras =
      Level1.step ctx method claim children extras := by
  unfold Level1.step
  split <;> rfl

mutual
  private theorem level1Tree_local (ctx : Context) (defs : List Definition)
      (proof : Level1.Appeal) :
      proof.checkTree (localContext ctx defs) = proof.checkTree ctx := by
    cases proof with
    | node method claim children extras =>
      simp only [Level1.Appeal.checkTree, level1Step_local, level1Forest_local]
  termination_by structural proof

  private theorem level1Forest_local (ctx : Context) (defs : List Definition)
      (proofs : List Level1.Appeal) :
      Level1.Appeal.checkForest (localContext ctx defs) proofs =
        Level1.Appeal.checkForest ctx proofs := by
    cases proofs with
    | nil => rfl
    | cons first rest =>
      simp only [Level1.Appeal.checkForest, level1Tree_local, level1Forest_local]
  termination_by structural proofs
end

theorem local_accepts_iff {ctx : Context} {defs : List Definition} {proof : Level1.Appeal}
    {claim : Formula} :
    Level1.level.Accepts (localContext ctx defs) proof claim ↔ Level1.level.Accepts ctx proof claim := by
  simp only [Level1.accepts_iff, level1Tree_local]

private theorem orderedWitnesses {ctx : Context} (claims : List Formula)
    (proved : ∀ f ∈ claims, Level1.Derives ctx f) :
    ∃ children : List Level1.Appeal, children.map Level1.Appeal.claim = claims ∧
      Level1.Appeal.checkForest ctx children = true := by
  induction claims with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons claim rest ih =>
    obtain ⟨head, accepted⟩ := Level1.derives_witness (proved claim (by simp))
    obtain ⟨checked, exactClaim⟩ := Level1.accepts_iff.mp accepted
    obtain ⟨tail, exactRest, tailChecked⟩ := ih (fun f member => proved f (List.mem_cons_of_mem _ member))
    exact ⟨head :: tail, by simp [exactClaim, exactRest], by
      simp [Level1.Appeal.checkForest, checked, tailChecked]⟩

theorem compile_trace_witness {ctx : Context} {defs : List Definition}
    (ready : Wrapper.SourceContext ctx) {claim : Formula} {children : List Level1.Appeal}
    {trace : Trace}
    (guard : compileTraceGuard (localContext ctx defs) claim (children.map Level1.Appeal.claim) trace = true)
    (inputs : traceInputsOk (localContext ctx defs) trace = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, trace.compile (localContext ctx defs) children = some proof ∧
      Level1.level.Accepts ctx proof claim := by
  rw [compileTraceGuard_eq] at guard
  have localReady := localSourceContext ready defs
  have localChecked := (level1Forest_local ctx defs children).trans checked
  obtain ⟨proof, compiled, _, accepts⟩ :=
    compile_trace_lower rfl guard (traceArities localReady) (traceFacts localReady trace inputs) localChecked
  exact ⟨proof, compiled, local_accepts_iff.mp accepts⟩

private theorem compatible_rewrites {goal : Formula} {steps : List CcStep}
    (chain : CompatibleFrom goal steps) :
    ∀ step ∈ steps, ∃ trace, step.evidence = .rewrite trace := by
  induction chain with
  | nil => simp
  | @cons goal first rest residual _ more =>
    intro step member
    rcases List.mem_cons.mp member with rfl | member
    · cases evidence : step.evidence with
      | rewrite trace => exact ⟨trace, rfl⟩
      | contradiction extras => simp [CcStep.residualGoal, evidence] at residual
    · exact more step member

private theorem ccsteps_compiles {ctx : Context} (ready : Wrapper.SourceContext ctx)
    {first : CcStep} {rest : List CcStep} {children : List Level1.Appeal}
    (guard : (ccstepsAppeal first rest children).sourceGuard ctx = true)
    (chain : CompatibleFrom first.originalGoal rest)
    (inputs : (first :: rest).all (ccstepInputsOk ctx) = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, compileCcsteps ctx first rest children = some proof ∧
      Level1.level.Accepts ctx proof (rest.getLast?.getD first).originalGoal := by
  have tailFacts : ∀ step ∈ rest, step.rewriteFacts ctx := by
    intro step member
    obtain ⟨trace, evidence⟩ := compatible_rewrites chain step member
    exact rewriteFacts ready evidence (List.all_eq_true.mp inputs step (List.mem_cons_of_mem _ member))
  have headInputs := List.all_eq_true.mp inputs first (List.mem_cons_self ..)
  obtain ⟨term, box, evidence⟩ := first
  cases evidence with
  | rewrite trace =>
    apply compileCcsteps_of_guard guard (traceArities ready) _ checked
    intro step member
    rcases List.mem_cons.mp member with rfl | member
    · exact rewriteFacts ready rfl headInputs
    · exact tailFacts step member
  | contradiction extras =>
    exact compileCcsteps_of_contradiction_head guard (traceArities ready)
      ((contradictionInputsOk_iff ctx box extras).mp headInputs) tailFacts checked

theorem compile_ccsteps_witness {ctx : Context} {defs : List Definition}
    (ready : Wrapper.SourceContext ctx) {claim : Formula} {children : List Level1.Appeal}
    {first : CcStep} {rest : List CcStep}
    (guard : compileCcstepsGuard (localContext ctx defs) claim (children.map Level1.Appeal.claim)
      (first :: rest) = true)
    (inputs : (first :: rest).all (ccstepInputsOk (localContext ctx defs)) = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ proof, compileCcsteps (localContext ctx defs) first rest children = some proof ∧
      Level1.level.Accepts ctx proof claim := by
  rw [compileCcstepsGuard_eq] at guard
  obtain ⟨_, _, _, _, chain, root, _⟩ := (ccsteps_guard_iff _ _ first rest rfl).mp guard
  change claim = _ at root
  subst claim
  change (ccstepsAppeal first rest children).sourceGuard (localContext ctx defs) = true at guard
  obtain ⟨proof, compiled, accepts⟩ := ccsteps_compiles (localSourceContext ready defs) guard chain inputs
    ((level1Forest_local ctx defs children).trans checked)
  exact ⟨proof, compiled, local_accepts_iff.mp accepts⟩

private theorem level1Step_sound : Level6.PriorStep.Sound (prior := Level1.step) := by
  intro ctx method claim children extras _ accepted proved
  exact .step accepted proved

theorem check_step_derives {ctx : Context} {defs : List Definition} (ready : Wrapper.SourceContext ctx)
    {method : Level1.Method} {claim : Formula} {children : List Formula} {extras : Extras}
    (accepted : checkStep ctx defs method claim children extras = true)
    (proved : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  obtain ⟨guard, inputs⟩ := Bool.and_eq_true_iff.mp accepted
  unfold sourceStep Wrapper.step at guard
  split at guard
  · cases extras with
    | ccstepList steps =>
      cases steps with
      | nil => contradiction
      | cons first rest =>
        obtain ⟨proofs, claims, checked⟩ := orderedWitnesses children proved
        rw [← claims] at guard
        obtain ⟨_, _, accepts⟩ := compile_ccsteps_witness ready guard inputs checked
        exact Level1.level_contract accepts
    | _ => contradiction
  · cases extras with
    | compileTrace trace =>
      obtain ⟨proofs, claims, checked⟩ := orderedWitnesses children proved
      rw [← claims] at guard
      obtain ⟨_, _, accepts⟩ := compile_trace_witness ready guard inputs checked
      exact Level1.level_contract accepts
    | _ => contradiction
  · cases extras with
    | inherited value =>
      exact Level7.step_derives level1Step_sound ready.toLevel7.toLevel6 guard proved
    | _ => contradiction

mutual
  theorem check_tree_derives {ctx : Context} (ready : Wrapper.SourceContext ctx) (defs : List Definition)
      (core : Core) (accepted : checkTree ctx defs core = true) : Level1.Derives ctx core.claim := by
    cases core with
    | node method claim children extras =>
      obtain ⟨step, forest⟩ := Bool.and_eq_true_iff.mp accepted
      exact check_step_derives ready step (check_forest_derives ready defs children forest)
  termination_by structural core

  private theorem check_forest_derives {ctx : Context} (ready : Wrapper.SourceContext ctx)
      (defs : List Definition) (children : List Core) (accepted : checkForest ctx defs children = true) :
      ∀ f ∈ children.map Core.claim, Level1.Derives ctx f := by
    cases children with
    | nil => simp
    | cons first rest =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp accepted
      intro f member
      rcases List.mem_cons.mp member with rfl | member
      · exact check_tree_derives ready defs first head
      · exact check_forest_derives ready defs rest tail f member
  termination_by structural children
end

theorem check_witness {ctx : Context} {input : Appeal} (accepted : proofp ctx input = true) :
    ∃ proof, Level1.level.Accepts ctx proof input.claim := by
  obtain ⟨_, _, defs, core, _, ready, _, _, claim, checked⟩ :=
    (Wrapper.proofp_iff coreChecks ctx input).mp accepted
  change input.claim = core.claim at claim
  rw [claim]
  exact Level1.derives_witness (check_tree_derives ready defs core checked)

end Silmaril.Milawa.Level8.Mixed.Proofs
