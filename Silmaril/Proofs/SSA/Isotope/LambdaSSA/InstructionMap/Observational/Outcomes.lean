module

public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Observational.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.InstructionMap.Observational.Finite
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.InstructionMap.Observational.Divergence

public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay.RelabelProofs

open Institution.Observational
open Semantics.InstructionMap.Observational (fault_iff divergence_iff)

universe u v k a s

variable {Φ : Type u} {Ψ : Type v} {τ : Type k} [TypeFormers τ] [HasTy Φ τ] [HasTy Ψ τ]
  {Γ L : List τ}

/-- Exact native observations commute with opcode reduct, including faults,
primitive divergence and infinite native CFG execution. -/
theorem native_outcomes_map (f : Φ → Ψ) (typed : InstructionMap.PreservesTypes (τ := τ) f)
    (r : UB.Typed (Φ := Φ) Γ L) (M : Model.{v,a,s} Ψ Γ.length) (state : M.σ) :
    nativeOutcomes ⟨r.val.mapInstr f, r.property.mapInstr f typed⟩ M state =
      nativeOutcomes r (M.relabelReduct f) state := by
  let env := Morphism.SSAIter.envOfBound M.bound
  have agree := Morphism.SSAIter.envOfBound_agrees M.bound
  ext o
  rw [mem_nativeOutcomes_iff _ (env := env) agree, mem_nativeOutcomes_iff _ (M := M.relabelReduct f) (env := env) agree]
  cases o with
  | ret => exact Semantics.Region.Eval.mapInstr_iff f (fun _ _ _ _ _ => Iff.rfl)
  | fault => exact fault_iff f M.instr M.faults
  | diverge => exact divergence_iff f M.instr M.prim env r.val state

end Silmaril.Isotope.LambdaSSA.UB.Overlay.RelabelProofs
