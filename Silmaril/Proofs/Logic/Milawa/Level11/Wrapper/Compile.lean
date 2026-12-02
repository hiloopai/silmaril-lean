module

public import Silmaril.Logic.Milawa.Level11.Wrapper.Defs
public import Silmaril.Logic.Milawa.Level11.Thms

@[expose] public section

namespace Silmaril.Milawa.Level11.Wrapper.Proofs

variable {ctx : Context} {worlds : List World} {input : Wrapper.Input} {proof : Level1.Appeal}

theorem staticOk_iff : staticOk ctx worlds = true ↔ StaticFacts ctx worlds := by
  simp only [staticOk, aritiesOk, definitionsOk, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, Induct.sourceObligations_iff, and_assoc]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
    fun h => ⟨h.arities, h.definitions, h.worldsOk, h.induct⟩⟩

def environment (ok : staticOk ctx worlds = true) : Induct.FormulaEnvironment ctx :=
  let facts := staticOk_iff.mp ok
  Induct.sourceEnvironment (facts.arities ("IF", 3) (by simp [fixedArities]))
    (facts.arities ("EQUAL", 2) (by simp [fixedArities])) facts.induct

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

end Silmaril.Milawa.Level11.Wrapper.Proofs
