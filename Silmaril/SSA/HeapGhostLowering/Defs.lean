module

public import Silmaril.SSA.HeapWeakening.Thms

/-! # Eliminating ghost acquisitions in base SSA

Independent results for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11
and S2. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.HeapGhostLowering
open Ref SSA.Std SepAlg BasePreservation Escape AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty}

/-- Beside any owned input a frame can exclude every offered heap.
No uniform frame or fixed response is required. -/
def Blockable (Q : Assn (model N) (A :: Γ)) : Prop :=
  ∀ (γ : (model N).env Γ) (h : Heap N), ∃ g w, Join h g w ∧
    ∀ a p, p ∈ Q.sat (γ, a) → ∀ t, ¬ Join w p t

end SSA.HeapGhostLowering
