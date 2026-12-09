module

public import Silmaril.Logic.Institution.Room
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Admission predicates as signatures

For a fixed candidate type `α`, admissions are `Set α`, ordered by inclusion. In that
category an arrow goes from the stronger checker to the weaker checker. Signatures use
its categorical opposite: a signature arrow from the weaker to the stronger checker
then has a reduct from the stronger room's models to the weaker room's models.

Models are individual admitted candidates, with only identity morphisms. Sentences
are predicates on the common candidate type; satisfaction is membership. The reduct
retains the candidate and weakens only its admission proof, so sentence translation
can be the identity. In particular, it does not try to turn an arbitrary weakly
admitted candidate into one admitted by the stronger checker.
-/

@[expose] public section

namespace Silmaril.Logic.Institution.Admission

open CategoryTheory

universe u
variable {α : Type u}

/-- The Mathlib preorder category on these predicates uses allowed-set inclusion. -/
abbrev Predicate (α : Type u) := Set α

/-- Model reduction along an inclusion keeps the underlying candidate. -/
def reduct {A B : Predicate α} (h : A ≤ B) (M : A) : B :=
  ⟨M.val, h M.property⟩

/-- A checker room: admitted candidates satisfy exactly the predicates containing them. -/
def room (A : Predicate α) : Room.{u, u, u} :=
  ⟨Predicate α, Cat.of (Discrete ↥A), fun M φ => M.as.val ∈ φ⟩

/-- An inclusion in the opposite direction gives a corridor with contravariant reduct. -/
def corridor {A B : (Predicate α)ᵒᵖ} (f : A ⟶ B) : room A.unop ⟶ room B.unop :=
  ⟨id, Discrete.functor (fun M => Discrete.mk (reduct (leOfHom f.unop) M)),
    fun _ _ => Iff.rfl⟩

end Silmaril.Logic.Institution.Admission
