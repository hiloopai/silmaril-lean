module

public import Silmaril.SSA.BaseStructure.Standard.Thms

/-! # Shared runs and ambiguity of heap ownership

New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/inline-loss.md`. -/

@[expose] public section

namespace SSA.BasePreservation.JointExits
section Machine

open Nom Ref SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {W : Type} [NomSepAlg N W]
  {X : Type} [Nominal N X] {S : Sig} {I : Model N S W}

/-- No reachable node faults or blocks. Divergence is allowed. -/
def Running (I : Model N S W) (c : I.T X) (h : W) : Prop :=
  ¬ I.M.Faults c h ∧ ¬ I.M.Blocked c h

end Machine

open SepAlg
variable {N : Type} [DecidableEq N] [Infinite N] {X : Type}

/-- The same return and full heap admit two different ownerships of the visible
key. Both frames include the ambient frame. -/
def Cross (z : N) (s : Heap N) (P Q : Set (X × Heap N)) : Prop :=
  ∃ x h k f g w, (x, h) ∈ P ∧ (x, k) ∈ Q ∧ Join h f w ∧ Join k g w ∧
    (∃ a, Join s a f) ∧ (∃ b, Join s b g) ∧ z ∈ f.dom ∧ z ∉ g.dom

/-- Any footprint not owning z can instead own z when that cell is added. -/
def Offers (z : N) (U : Set (Heap N)) : Prop :=
  ∀ p ∈ U, z ∉ p.dom → ∃ v k a, Join k a (p.set z v) ∧ k ∈ U ∧ z ∉ a.dom

end SSA.BasePreservation.JointExits
