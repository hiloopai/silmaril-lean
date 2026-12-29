module

public import Mathlib.CategoryTheory.Category.PartialFun
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Silmaril.Prelude.NSet.Defs

/-! Nonempty carriers and pointed presentations. -/
@[expose] public section

open CategoryTheory
universe u

namespace Silmaril.Semantics.CategoryTheory

/-- The full subcategory of `Type` whose objects carry a `Nonempty` witness. -/
abbrev NonemptyType :=
  ObjectProperty.FullSubcategory (C := Type u) (fun X : Type u => Nonempty X)

/-- The canonical full inclusion into `Type`. -/
abbrev nonemptyTypeInclusion : NonemptyType ⥤ Type u :=
  ObjectProperty.ι (fun X : Type u => Nonempty X)

example : nonemptyTypeInclusion.Faithful := inferInstance
example : nonemptyTypeInclusion.Full := inferInstance

/-- Mathlib's strict pointed maps and its classical partial-map equivalence. -/
abbrev pointedCategory := Pointed

example : (partialFunEquivPointed.functor).Faithful := inferInstance
example : (partialFunEquivPointed.functor).Full := inferInstance

end Silmaril.Semantics.CategoryTheory

namespace Silmaril.NSet

def toNonemptyType {α : Type u} (S : NSet α) :
    Silmaril.Semantics.CategoryTheory.NonemptyType :=
  ⟨S.carrier, S.nonempty.to_subtype⟩

example {α : Type u} (S : NSet α) : Nonempty S.toNonemptyType.obj :=
  S.nonempty.to_subtype

end Silmaril.NSet
