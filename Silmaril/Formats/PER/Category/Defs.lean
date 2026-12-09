module

public import Silmaril.Formats.PER.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Silmaril.Semantics.CategoryTheory.Nonempty

@[expose] public section

open CategoryTheory
open Silmaril.Formats

namespace Silmaril.Formats.PER.Category

/-! `equalityPER` has full support: every carrier element satisfies the PER.
The pointed/partial embeddings therefore do not encode undefinedness as a PER
gap. Strictness is a property of which arrows lie in the selected image. -/

/-! The existing PER API is Type 0, so this comparison category is Type 0. -/
structure Obj where
  carrier : Type
  per : PER carrier

abbrev Support (X : Obj) := {x : X.carrier // X.per.Dom x}
abbrev Hom (X Y : Obj) := PER.Map X.per Y.per

@[ext] theorem hom_ext {X Y : Obj} {f g : Hom X Y} (h : f.fn = g.fn) : f = g := by
  cases f
  cases g
  cases h
  rfl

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

def nonemptyToPER : Silmaril.Semantics.CategoryTheory.NonemptyType ⥤ Obj where
  obj X := equalityPER X.obj
  map f :=
    { fn := fun x => ⟨f.hom x.val, by change f.hom x.val = f.hom x.val; rfl⟩
      respects := by intro x y h; change f.hom x.val = f.hom y.val; exact congrArg (fun z => f.hom z) h }
  map_id := by intro X; cases X; rfl
  map_comp := by intro X Y Z f g; cases X; cases Y; cases Z; cases f; cases g; rfl

def pointedToPER : Pointed.{0} ⥤ Obj where
  obj X := equalityPER X.X
  map f :=
    { fn := fun x => ⟨f.toFun x.val, by change f.toFun x.val = f.toFun x.val; rfl⟩
      respects := by intro x y h; change f.toFun x.val = f.toFun y.val; exact congrArg f.toFun h }
  map_id := by intro X; cases X; rfl
  map_comp := by intro X Y Z f g; cases X; cases Y; cases Z; cases f; cases g; rfl

noncomputable def partialFunToPER : PartialFun.{0} ⥤ Obj :=
  partialFunToPointed ⋙ pointedToPER

end Silmaril.Formats.PER.Category
