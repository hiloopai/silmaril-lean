module

public import Silmaril.SSA.AssertionIdeas.Guards

/-! # Invariants for Krishnaswami's bare, safety-sensitive iteration -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas

open AssertionPowerset
universe u
variable {H X Y : Type u}

/-- An ordinary invariant checks exits and back edges on reached heaps.
There is no quantification over extensions of those heaps. -/
def InductiveAt (c : X → Beh H (Y ⊕ X)) (I : Post H X) (Q : Post H Y) : Prop :=
  ∀ x, I x ⊆ raw (c x) (Sum.elim Q I)

end Silmaril.SSA.AssertionIdeas
