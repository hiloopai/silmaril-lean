module

public import Silmaril.Logic.Milawa.Level11.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level11.History.Thms

@[expose] public section

namespace Silmaril.Milawa.Level11.Wrapper.Proofs

variable {ctx : Context} {worlds : List World} {input : Wrapper.Input} {proof : Level1.Appeal}

theorem staticOk_iff : staticOk ctx worlds = true ↔ StaticFacts ctx worlds := by
  simp only [staticOk, aritiesOk, definitionsOk, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, Induct.sourceObligations_iff, Fertilize.sourceObligations_iff,
    ConditionalEqsubst.sourceObligations_iff, Elim.sourceObligations_iff, and_assoc]
  exact ⟨fun ⟨arity, defs, worlds, induct, fertilize, eqsubst, elim⟩ =>
      ⟨arity, defs, worlds, induct, fertilize, eqsubst, elim⟩,
    fun h => ⟨h.arities, h.definitions, h.worldsOk, h.induct, h.fertilize, h.conditionalEqsubst, h.elim⟩⟩

def environment (ok : staticOk ctx worlds = true) : CompilerEnvironment ctx :=
  let facts := staticOk_iff.mp ok
  have equal := facts.arities ("EQUAL", 2) (by simp [fixedArities])
  have notArity := facts.arities ("NOT", 1) (by simp [fixedArities])
  ⟨Induct.sourceEnvironment (facts.arities ("IF", 3) (by simp [fixedArities])) equal facts.induct,
    ⟨equal, notArity, facts.fertilize⟩,
    ⟨equal, notArity, facts.conditionalEqsubst⟩,
    ⟨facts.arities ("CAR", 1) (by simp [fixedArities]),
      facts.arities ("CDR", 1) (by simp [fixedArities]),
      facts.arities ("CONSP", 1) (by simp [fixedArities]),
      facts.arities ("CONS", 2) (by simp [fixedArities]), facts.elim⟩⟩

theorem fertilize_complete {extras : Fertilize.Extras} {old current : Goals}
    {children : List Level1.Appeal} (static : staticOk ctx worlds = true)
    (source : Tactic.sourceStepOk ctx (.fertilize extras) old current = true)
    (ordered : goalFormulas current = some (children.map Level1.Appeal.claim))
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ prior, Tactic.compileStep ctx (some (environment static)) (.fertilize extras)
        old current children = some prior ∧
      goalFormulas old = some (prior.map Level1.Appeal.claim) ∧
      Level1.Appeal.checkForest ctx prior = true ∧
      prior.drop 1 = children.drop 1 := by
  obtain ⟨prior, compiled⟩ := Fertilize.compileStepWith_complete
    (environment static).fertilize source ordered checked
  obtain ⟨_, goals, verified, first, output⟩ := Fertilize.compileStepWith_checked compiled
  exact ⟨prior, compiled, goals, verified, by rw [output]; rfl⟩

theorem conditionalEqsubst_complete {variant : ConditionalEqsubst.Variant}
    {extras : ConditionalEqsubst.Extras} {old current : Goals} {children : List Level1.Appeal}
    (static : staticOk ctx worlds = true)
    (source : Tactic.sourceStepOk ctx (.conditionalEqsubst variant extras) old current = true)
    (ordered : goalFormulas current = some (children.map Level1.Appeal.claim))
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ prior, Tactic.compileStep ctx (some (environment static)) (.conditionalEqsubst variant extras)
        old current children = some prior ∧
      goalFormulas old = some (prior.map Level1.Appeal.claim) ∧
      Level1.Appeal.checkForest ctx prior = true ∧
      ConditionalEqsubst.SourceSelection variant extras old children ∧
      (variant = .first → prior.drop 1 = children.drop 3) := by
  obtain ⟨prior, compiled⟩ := ConditionalEqsubst.compileStepWith_complete
    (environment static).conditionalEqsubst source ordered checked
  obtain ⟨_, goals, verified, selection, tail⟩ := ConditionalEqsubst.compileStepWith_checked compiled
  exact ⟨prior, compiled, goals, verified, selection, tail⟩

theorem elim_complete {variant : Elim.Variant} {names : Elim.Names} {old current : Goals}
    {children : List Level1.Appeal} (static : staticOk ctx worlds = true)
    (source : Tactic.sourceStepOk ctx (.elim variant names) old current = true)
    (ordered : goalFormulas current = some (children.map Level1.Appeal.claim))
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ prior, Tactic.compileStep ctx (some (environment static)) (.elim variant names)
        old current children = some prior ∧
      goalFormulas old = some (prior.map Level1.Appeal.claim) ∧
      Level1.Appeal.checkForest ctx prior = true ∧ Elim.FirstTail variant names old children prior := by
  obtain ⟨prior, compiled⟩ := Elim.compileStepWith_complete
    (environment static).elim source ordered checked
  obtain ⟨_, goals, verified, tail⟩ := Elim.compileStepWith_checked compiled
  exact ⟨prior, compiled, goals, verified, tail⟩

def compile (ctx : Context) (input : Wrapper.Input) : Option Level1.Appeal :=
  if static : staticOk ctx input.core.worlds = true then
    if contextShapeOk ctx && input.claim == input.core.claim then
      compileCore ctx (some (environment static)) input.core
    else none
  else none

theorem compile_checked (h : compile ctx input = some proof) :
    input.sourceOk ctx = true ∧ Level1.level.Accepts ctx proof input.claim := by
  unfold compile at h
  split at h
  next static =>
    split at h
    next valid =>
      obtain ⟨shape, claim⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨core, accepted⟩ := compileCore_checked h
      exact ⟨by simp [Input.sourceOk, shape, static, claim, core], (beq_iff_eq.mp claim).symm ▸ accepted⟩
    next => cases h
  next => cases h

theorem compile_complete (ready : input.historyCheck ctx = true) :
    ∃ proof, compile ctx input = some proof ∧ Level1.level.Accepts ctx proof input.claim := by
  obtain ⟨checks, checked⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨sourceAndBridge, runtime⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨source, bridges⟩ := Bool.and_eq_true_iff.mp sourceAndBridge
  have facts := Bool.and_eq_true_iff.mp source
  have core := facts.2
  have claim := (Bool.and_eq_true_iff.mp facts.1).2
  obtain ⟨shape, static⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp facts.1).1
  obtain ⟨proof, compiled⟩ := compileCore_complete (environment static) core bridges runtime checked
  have result : compile ctx input = some proof := by simp [compile, static, shape, claim, compiled]
  exact ⟨proof, result, (compile_checked result).2⟩

end Silmaril.Milawa.Level11.Wrapper.Proofs
