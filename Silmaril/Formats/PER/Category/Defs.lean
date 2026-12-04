module

public import Silmaril.Formats.PER.Defs
public import Mathlib.CategoryTheory.Category.Basic

@[expose] public section

open CategoryTheory
open Silmaril.Formats

namespace Silmaril.Formats.PER.Category

/-! The existing PER API is Type 0, so this comparison category is Type 0. -/
structure Obj where
  carrier : Type
  per : PER carrier

abbrev Support (X : Obj) := {x : X.carrier // X.per.Dom x}
abbrev Hom (X Y : Obj) := PER.Map X.per Y.per

instance : Category Obj where
  Hom := Hom
  id X := { fn := _root_.id, respects := by intro x y h; exact h }
  comp f g := { fn := g.fn ∘ f.fn, respects := by intro x y h; exact g.respects _ _ (f.respects _ _ h) }
  id_comp := by intro X Y f; cases f; rfl
  comp_id := by intro X Y f; cases f; rfl
  assoc := by intro W X Y Z f g h; cases f; cases g; cases h; rfl

def quotientMap {X Y : Obj} (f : X ⟶ Y) : X.per.Quotient → Y.per.Quotient :=
  PER.Map.quotient f

def equalityPER (α : Type) : Obj := { carrier := α, per := PER.equality α }

end Silmaril.Formats.PER.Category
