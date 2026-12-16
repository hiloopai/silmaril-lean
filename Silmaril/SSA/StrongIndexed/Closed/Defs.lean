module

public import Silmaril.SSA.StrongIndexed.Realization.Thms
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Algebras of a strong monad in context

The generalized elements of the enriched hom between two Eilenberg–Moore
algebras are maps linear in their second argument. This construction
addresses Neel Krishnaswami's `notes/proofs.md` §8.10 over closed bases.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Closed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (StrongMonad Distributive)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
variable {T : StrongMonad V} {Γ Δ X Y : V} {P Q : T.toMonad.Algebra}

/-- Extend a parameterized map on generators to a map on computations. -/
def extend (Q : T.toMonad.Algebra) (f : Γ ⊗ X ⟶ Q.A) : Γ ⊗ T.obj X ⟶ Q.A :=
  T.str Γ X ≫ T.map f ≫ Q.a

/-- The strength transports the parameter across an algebra operation. -/
def Linear (P Q : T.toMonad.Algebra) (f : Γ ⊗ P.A ⟶ Q.A) : Prop :=
  Γ ◁ P.a ≫ f = extend Q f

/-- Contextual homomorphisms. -/
abbrev Arr (Γ : V) (P Q : T.toMonad.Algebra) := {f : Γ ⊗ P.A ⟶ Q.A // Linear P Q f}

/-- Independent context composition. -/
def nest {Z : V} (f : Δ ⊗ X ⟶ Y) (g : Γ ⊗ Y ⟶ Z) : (Γ ⊗ Δ) ⊗ X ⟶ Z :=
  (α_ Γ Δ X).hom ≫ Γ ◁ f ≫ g

/-- Composition with a shared context. -/
def seq {Z : V} (f : Γ ⊗ X ⟶ Y) (g : Γ ⊗ Y ⟶ Z) : Γ ⊗ X ⟶ Z :=
  lift (fst Γ X) f ≫ g

end Silmaril.SSA.StrongIndexed.Closed
