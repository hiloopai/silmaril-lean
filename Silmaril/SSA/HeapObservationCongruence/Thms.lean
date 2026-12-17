module

public import Silmaril.SSA.HeapObservationCongruence.Defs
import Silmaril.Proofs.SSA.HeapObservationCongruence.Stage

/-! # Staging observations through fresh allocation

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11 and S2.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.HeapObservationCongruence
open Ref SSA.Std BaseStructure BasePreservation Escape AllocationCongruence StagedObservation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {ε : Fx} {m : Mode}

/-- Cross fresh allocations even with active read-only invariance and
effect transfer. Staging leaves existing labels and parallel nodes intact.
The region need not be a finite producer. -/
theorem staged (d : WithHeap (.reg m L r P ε)) :
    WithHeap (.reg m L (stage true r) P ε) ∧ WithHeap (.eqReg L r (stage true r) P) :=
  Proofs.staged d

end SSA.HeapObservationCongruence
