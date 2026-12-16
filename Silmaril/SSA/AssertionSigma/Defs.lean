module

public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Observable answers

Neel Krishnaswami, *SSA v2*, `notes/lab-sigma.md` §§1, 3–6. These
new definitions use the external, classical reading of a test. An exit
type can include the label, its payload, the final heap and an error tag.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma

variable {X Y Z : Type*}

/-- Tests whose success can be observed. Closure properties are supplied by each setting. -/
abbrev Tests (X : Type*) := Set (Set X)

/-- Some finite result satisfies the postcondition. -/
def may (r : X → Set Y) (Q : Set Y) : Set X := {x | (r x ∩ Q).Nonempty}

/-- Every finite result satisfies the postcondition. Error exits must be excluded by Q. -/
def liberal (r : X → Set Y) (Q : Set Y) : Set X := {x | r x ⊆ Q}

/-- Admissibility of a region in a concrete observation model. -/
def Observable (A : Tests X) (B : Tests Y) (r : X → Set Y) : Prop :=
  ∀ Q ∈ B, may r Q ∈ A

/-- The points indistinguishable from possible outcomes by positive tests. -/
def hull (B : Tests Y) (K : Set Y) : Set Y :=
  {y | ∀ Q ∈ B, y ∈ Q → (K ∩ Q).Nonempty}

/-- Relative may-refinement, in the direction used by §6.1. -/
def Refines (B : Tests Y) (P : Set X) (r s : X → Set Y) : Prop :=
  ∀ Q ∈ B, P ∩ may r Q ⊆ may s Q

/-- Equality on the precondition for every admissible continuation. -/
def Agrees (B : Tests Y) (P : Set X) (r s : X → Set Y) : Prop :=
  ∀ Q ∈ B, P ∩ may r Q = P ∩ may s Q

/-- A blocked guard has no results. -/
def guard (P : Set X) (r : X → Set Y) (x : X) : Set Y := {y | x ∈ P ∧ y ∈ r x}

/-- Substitute a region at each exit. -/
def seq (r : X → Set Y) (s : Y → Set Z) (x : X) : Set Z :=
  {z | ∃ y ∈ r x, z ∈ s y}

/-- The graph of a deterministic partial behaviour. -/
def graph (f : X → Option Y) (x : X) : Set Y := {y | f x = some y}

end Silmaril.SSA.AssertionSigma
