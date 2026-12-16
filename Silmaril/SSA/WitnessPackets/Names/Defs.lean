module

public import Silmaril.SSA.WitnessPackets.Defs
public import Silmaril.SSA.RecordBasis.Defs

/-! # Spare names in the original witness fibers -/

@[expose] public noncomputable section

namespace SSA.WitnessPackets

open Ref Nom SSA.Std RecordSaturation

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}

/-- Number of distinct names of the argument absent from the environment. -/
def missing (γ : (model N).env Γ) (x : (model N).ty A) : ℕ :=
  (supp (𝔸 := N) x \ supp γ).card

/-- A fresh set of `missing γ x` addresses can occur in one admissible witness.
The witness can depend on the set and on the owned heap. Addresses appearing
only as stored pointers are **not** excluded by disjointness from the domain. -/
def SpareNames (P : Assn (model N) (A :: Y :: Γ)) : Prop :=
  ∀ γ x w, w ∈ (hidden P).sat (γ, x) →
    ∀ K : Finset N, K.card = missing γ x → Disjoint K (supp (γ, x) ∪ w.dom) →
      ∃ y : (model N).ty Y, K ⊆ supp y ∧ w ∈ (P.star .top).sat ((γ, y), x)

/-- On this exact heap, every candidate set can be supplied by one witness.
There is no requirement to supply different sets simultaneously. -/
def Supplies (P : Assn (model N) (A :: Y :: Γ)) (γ : (model N).env Γ) (x : (model N).ty A)
    (w : Heap N) : Prop :=
  ∀ K : Finset N, K.card = missing γ x → Disjoint K (supp (γ, x) ∪ w.dom) →
    ∃ y : (model N).ty Y, K ⊆ supp y ∧ w ∈ P.sat ((γ, y), x)

/-- Test only minimal heaps of the hidden entry. At each environment and
argument, either all such heaps admit visible arguments or all supply keys. -/
def InputCover (P : Assn (model N) (A :: Y :: Γ)) : Prop :=
  ∀ γ x, let B := (RecordBasis.basis (hidden P)).sat (γ, x)
    B ⊆ (hidden (visible P)).sat (γ, x) ∨ ∀ w ∈ B, Supplies P γ x w

end SSA.WitnessPackets
