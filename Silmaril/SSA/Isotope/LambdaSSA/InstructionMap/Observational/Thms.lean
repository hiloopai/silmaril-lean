module

public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Observational.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms
public import Silmaril.SSA.Isotope.Institution.UndefinedBehaviour.LambdaSSA.Overlay.Thms
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.InstructionMap.Observational.Outcomes

public section

namespace Silmaril.Isotope.LambdaSSA.UB.Overlay

open Institution.Observational

universe u v k a s

variable {Φ : Type u} {Ψ : Type v} {τ : Type k} [TypeFormers τ] [HasTy Φ τ] [HasTy Ψ τ]
  {Γ L : List τ}

/-- Exact native observations commute with opcode reduct, including faults,
primitive divergence and infinite native CFG execution. -/
theorem nativeOutcomes_mapInstr (f : Φ → Ψ) (typed : InstructionMap.PreservesTypes (τ := τ) f)
    (r : UB.Typed (Φ := Φ) Γ L) (M : Model.{v,a,s} Ψ Γ.length) (state : M.σ) :
    nativeOutcomes ⟨r.val.mapInstr f, r.property.mapInstr f typed⟩ M state =
      nativeOutcomes r (M.relabelReduct f) state :=
  RelabelProofs.native_outcomes_map f typed r M state

end Silmaril.Isotope.LambdaSSA.UB.Overlay
