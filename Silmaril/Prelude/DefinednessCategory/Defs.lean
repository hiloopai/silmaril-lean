module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Silmaril.Prelude.Definedness.Defs

/-! # Categories of predicate-defined carriers

This module presents one bundled carrier type together with a predicate `D` in three categories.
Definedness morphisms preserve `D`, undefinedness morphisms preserve `¬ D`, and both-preserving
morphisms carry both laws. The predicate is an arbitrary proposition, so one carrier can support
multiple category objects with different definedness choices. The truth convention is `D x` for
a defined value and `¬ D x` for an undefined value.
-/

@[expose] public section

namespace Silmaril.Prelude.DefinednessCategory

open CategoryTheory

universe u

/-- A type equipped with an arbitrary predicate of defined values. -/
structure Carrier where
  carrier : Type u
  D : carrier → Prop

instance : CoeSort (Carrier.{u}) (Type u) := ⟨Carrier.carrier⟩

/-- The presentation whose morphisms preserve definedness. -/
structure DefinedObj where
  toCarrier : Carrier.{u}

instance : CoeSort (DefinedObj.{u}) (Type u) := ⟨fun X => X.toCarrier.carrier⟩

namespace DefinedObj

abbrev D (X : DefinedObj.{u}) : X → Prop := X.toCarrier.D

@[ext] structure Hom (X Y : DefinedObj.{u}) where
  fn : X → Y
  preserves : PreservesDefinedBy X.D Y.D fn

instance : Category (DefinedObj.{u}) where
  Hom := Hom
  id _ := ⟨id, fun _ h => h⟩
  comp f g := ⟨g.fn ∘ f.fn, fun x h => g.preserves (f.fn x) (f.preserves x h)⟩

@[simp] theorem id_fn (X : DefinedObj.{u}) : (𝟙 X : X ⟶ X).fn = id := rfl
@[simp] theorem comp_fn {X Y Z : DefinedObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fn = g.fn ∘ f.fn := rfl

def homMk {X Y : DefinedObj.{u}} (f : X → Y)
    (h : PreservesDefinedBy X.D Y.D f) : X ⟶ Y := ⟨f, h⟩

end DefinedObj

/-- The presentation whose morphisms preserve undefinedness. -/
structure UndefinedObj where
  toCarrier : Carrier.{u}

instance : CoeSort (UndefinedObj.{u}) (Type u) := ⟨fun X => X.toCarrier.carrier⟩

namespace UndefinedObj

abbrev D (X : UndefinedObj.{u}) : X → Prop := X.toCarrier.D

@[ext] structure Hom (X Y : UndefinedObj.{u}) where
  fn : X → Y
  preserves : PreservesUndefinedBy X.D Y.D fn

instance : Category (UndefinedObj.{u}) where
  Hom := Hom
  id _ := ⟨id, fun _ h => h⟩
  comp f g := ⟨g.fn ∘ f.fn, fun x h => g.preserves (f.fn x) (f.preserves x h)⟩

@[simp] theorem id_fn (X : UndefinedObj.{u}) : (𝟙 X : X ⟶ X).fn = id := rfl
@[simp] theorem comp_fn {X Y Z : UndefinedObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fn = g.fn ∘ f.fn := rfl

def homMk {X Y : UndefinedObj.{u}} (f : X → Y)
    (h : PreservesUndefinedBy X.D Y.D f) : X ⟶ Y := ⟨f, h⟩

end UndefinedObj

/-- The presentation whose morphisms preserve both predicates. -/
structure BothObj where
  toCarrier : Carrier.{u}

instance : CoeSort (BothObj.{u}) (Type u) := ⟨fun X => X.toCarrier.carrier⟩

namespace BothObj

abbrev D (X : BothObj.{u}) : X → Prop := X.toCarrier.D

@[ext] structure Hom (X Y : BothObj.{u}) where
  fn : X → Y
  preservesDefined : PreservesDefinedBy X.D Y.D fn
  preservesUndefined : PreservesUndefinedBy X.D Y.D fn

instance : Category (BothObj.{u}) where
  Hom := Hom
  id _ := ⟨id, fun _ h => h, fun _ h => h⟩
  comp f g := ⟨g.fn ∘ f.fn, fun x h => g.preservesDefined (f.fn x) (f.preservesDefined x h),
    fun x h => g.preservesUndefined (f.fn x) (f.preservesUndefined x h)⟩

@[simp] theorem id_fn (X : BothObj.{u}) : (𝟙 X : X ⟶ X).fn = id := rfl
@[simp] theorem comp_fn {X Y Z : BothObj.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fn = g.fn ∘ f.fn := rfl

def homMk {X Y : BothObj.{u}} (f : X → Y)
    (h : PreservesDefinednessBy X.D Y.D f) : X ⟶ Y := ⟨f, h.1, h.2⟩

end BothObj


/-- The comparison functor forgetting preservation of undefinedness. -/
def bothToDefined : BothObj ⥤ DefinedObj := {
  obj X := ⟨X.toCarrier⟩
  map f := ⟨f.fn, f.preservesDefined⟩
  map_id _ := rfl
  map_comp _ _ := rfl
}

/-- The comparison functor forgetting preservation of definedness. -/
def bothToUndefined : BothObj ⥤ UndefinedObj := {
  obj X := ⟨X.toCarrier⟩
  map f := ⟨f.fn, f.preservesUndefined⟩
  map_id _ := rfl
  map_comp _ _ := rfl
}

/-- The carrier-type forgetful functor for definedness-preserving maps. -/
def forgetDefined : DefinedObj ⥤ Type u := {
  obj X := X
  map f := TypeCat.ofHom f.fn
  map_id _ := rfl
  map_comp _ _ := rfl
}

/-- The carrier-type forgetful functor for undefinedness-preserving maps. -/
def forgetUndefined : UndefinedObj ⥤ Type u := {
  obj X := X
  map f := TypeCat.ofHom f.fn
  map_id _ := rfl
  map_comp _ _ := rfl
}

/-- The carrier-type forgetful functor for maps preserving both strata. -/
def forgetBoth : BothObj ⥤ Type u := {
  obj X := X
  map f := TypeCat.ofHom f.fn
  map_id _ := rfl
  map_comp _ _ := rfl
}

/-- An identity-on-carrier definedness morphism induced by predicate inclusion. -/
def definedIdentityOfLe {α : Type u} {D E : α → Prop}
    (h : ∀ ⦃x⦄, D x → E x) :
    (⟨⟨α, D⟩⟩ : DefinedObj) ⟶ ⟨⟨α, E⟩⟩ :=
  ⟨id, h⟩

/-- An identity-on-carrier undefinedness morphism induced by predicate inclusion in the opposite direction. -/
def undefinedIdentityOfLe {α : Type u} {D E : α → Prop}
    (h : ∀ ⦃x⦄, D x → E x) :
    (⟨⟨α, E⟩⟩ : UndefinedObj) ⟶ ⟨⟨α, D⟩⟩ :=
  ⟨id, fun _ hn hd => hn (h hd)⟩

end Silmaril.Prelude.DefinednessCategory
