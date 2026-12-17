module

public import Silmaril.SSA.HeapGhostLowering.Defs
import Silmaril.Proofs.SSA.HeapGhostLowering.Peel

/-! # Ghost acquisitions and weakening in the standard heap

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11,
S2 and S7. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.HeapGhostLowering
open Ref SSA.Std BasePreservation AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {P U : Assn (model N) Γ} {Q : Assn (model N) (A :: Γ)}
  {r : RTm (model N) (A :: Γ) l .reg} {t : RTm (model N) Γ l .reg} {m : Mode} {ε : Fx}

/-- A key common to all offers suffices. It can depend on the environment. -/
theorem Blockable.of_key (key : ∀ γ, ∃ k, ∀ a p, p ∈ Q.sat (γ, a) → k ∈ p.dom) :
    Blockable Q :=
  Proofs.of_key key

/-- No inhabited standalone acquisition of a blockable resource admits
total mode or any of the three grades, even through equation transfer. -/
theorem Blockable.flags (ok : Blockable Q) (d : WithHeap (.reg m L (.inhale A Q r) P ε))
    {γ : (model N).env Γ} (h : (P.sat γ).Nonempty) : m = .part ∧ ¬ ε.ro ∧ ¬ ε.det ∧ ¬ ε.nb :=
  Proofs.flags ok d h

/-- Invert a standalone unit acquisition without restricting the proof rules. -/
theorem Blockable.peel (ok : Blockable (U.wk (A := .unit)))
    (d : WithHeap (.reg m L (.inhale .unit U.wk t.wk) P ε)) :
    WithHeap (.reg m L t (U.star P) Fx.none) :=
  Proofs.peel ok d

end SSA.HeapGhostLowering
