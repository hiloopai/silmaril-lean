module

public import Silmaril.SSA.AssertionSigma.Order.Thms
public import Mathlib.Topology.Sober
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice

/-! # Representation on observable continuations (*SSA v2*, `lab-sigma.md` §4.2) -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma

variable {X Y : Type*}

/-- Only the values of the transformer on permitted tests matter. -/
def Represents (B : Tests Y) (F : Set Y → Set X) (r : X → Set Y) : Prop :=
  ∀ Q ∈ B, F Q = may r Q

/-- Preserve every cover by observable tests. The union need not itself be observable. -/
def PreservesCovers (B : Tests Y) (F : Set Y → Set X) : Prop :=
  ∀ Q ∈ B, ∀ S ⊆ B, Q ⊆ ⋃₀ S → F Q ⊆ ⋃₀ (F '' S)

/-- Preserve all unions, including the empty one. Used for union-closed tests. -/
def PreservesUnions (B : Tests Y) (F : Set Y → Set X) : Prop :=
  ∀ S ⊆ B, F (⋃₀ S) = ⋃₀ (F '' S)

/-- Binary meet preservation does not require preservation of top. -/
def PreservesInter (B : Tests Y) (F : Set Y → Set X) : Prop :=
  ∀ U ∈ B, ∀ W ∈ B, F (U ∩ W) = F U ∩ F W

/-- Remove all points ruled out by a failed observation. -/
def kernel (B : Tests Y) (F : Set Y → Set X) (x : X) : Set Y :=
  {y | ∀ Q ∈ B, y ∈ Q → x ∈ F Q}

/-- Observable truth in the topological model. -/
def opens (Y : Type*) [TopologicalSpace Y] : Tests Y := {Q | IsOpen Q}

/-- Demonic continuity on unrestricted postconditions. Directed families are nonempty. -/
def PreservesDirected (F : Set Y → Set X) : Prop :=
  ∀ S : Set (Set Y), S.Nonempty → DirectedOn (· ⊆ ·) S → F (⋃₀ S) = ⋃₀ (F '' S)

end Silmaril.SSA.AssertionSigma
