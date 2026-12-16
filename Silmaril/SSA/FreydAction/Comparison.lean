module

public import Silmaril.SSA.FreydAction.Model
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.IsoCat

/-! # Equivalence of computation categories over the value category -/

@[expose] public section

namespace SSA.FreydAction

open CategoryTheory PremonoidalCategory
open scoped MonoidalCategory

universe u v s w t
variable {V : Type u} {C : Type s} [Category.{v} V] [Category.{w} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  {J : V ⥤ C} [FreydCategory J]

local notation "T" => Functor.StrongPremonoidal.tensorIso (J := J)
local notation "U" => Functor.StrongPremonoidal.unitIso (J := J)

open SequentialFoundations (Computation includePure)
open Limits

variable [Distributive V] {F : Freyd.{t} V}

namespace Representation

variable (E : Representation J F)

/-- Realize every computation at the object assigned by the native pure functor. -/
def functor : Computation F ⥤ C where
  obj X := J.obj X.val
  map f := E.hom _ _ f
  map_id _ := (E.map_pure _).trans (J.map_id _)
  map_comp f g := E.map_comp f g

theorem overBase : includePure F ⋙ E.functor = J :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (E.map_pure f))

def fullyFaithful : E.functor.FullyFaithful where
  preimage f := (E.hom _ _).symm f
  map_preimage f := (E.hom _ _).apply_symm_apply f
  preimage_map f := (E.hom _ _).symm_apply_apply f

theorem obj_bijective : Function.Bijective E.functor.obj :=
  (FreydCategory.obj_bijective (J := J)).comp
    (show Function.Bijective (Computation.val : Computation F → V) from
      ⟨fun _ _ h => congrArg Computation.mk h, fun a => ⟨⟨a⟩, rfl⟩⟩)

instance : E.functor.IsIso where
  faithful := E.fullyFaithful.faithful
  full := E.fullyFaithful.full
  bijective_obj := E.obj_bijective

/-- Use the actual bijection of objects. This avoids arbitrary, possibly
noncentral, choices of isomorphisms to objects in the image. -/
noncomputable def isomorphism : IsoCat (Computation F) C := E.functor.asIsomorphism

/-- Both natural isomorphisms come from equalities of functors. -/
noncomputable def equivalence : Computation F ≌ C := E.isomorphism.toEquivalence

theorem inverseOverBase_eq : J ⋙ E.equivalence.inverse = includePure F := by
  have h := congrArg (· ⋙ E.isomorphism.inverse) E.overBase.symm
  have k : E.functor ⋙ E.isomorphism.inverse = 𝟭 _ := E.isomorphism.unit_eq.symm
  exact h.trans (by rw [Functor.assoc, k, Functor.comp_id])

include E in
/-- Binary and nullary coproduct preservation is necessary for this presentation. -/
theorem preservesSums : PreservesFiniteCoproducts J := by
  have := SequentialFoundations.preservesSums F
  rw [← E.overBase]
  infer_instance

/-- These are exactly the native comparison maps, now between computation categories. -/
def unitIso : 𝟙_ C ≅ E.functor.obj (𝟙_ (Computation F)) := U

def tensorIso (X Y : Computation F) :
    E.functor.obj X ⊗ E.functor.obj Y ≅ E.functor.obj (X ⊗ Y) :=
  T X.val Y.val

end Representation
end SSA.FreydAction
