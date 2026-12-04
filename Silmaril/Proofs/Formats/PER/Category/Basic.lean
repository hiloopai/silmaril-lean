module

public import Silmaril.Formats.PER.Category.Defs
public import Silmaril.Semantics.CategoryTheory.Nonempty

@[expose] public section

open CategoryTheory
open Silmaril.Formats
open Silmaril.Semantics.CategoryTheory

namespace Silmaril.Proofs.Formats.PER.Category

def nonemptyToPER : Silmaril.Semantics.CategoryTheory.NonemptyType ⥤ Silmaril.Formats.PER.Category.Obj where
  obj X := Silmaril.Formats.PER.Category.equalityPER X.obj
  map f :=
    { fn := fun x => ⟨f.hom x.val, by change f.hom x.val = f.hom x.val; rfl⟩
      respects := by intro x y h; change f.hom x.val = f.hom y.val; exact congrArg (fun z => f.hom z) h }
  map_id := by intro X; cases X; rfl
  map_comp := by intro X Y Z f g; cases X; cases Y; cases Z; cases f; cases g; rfl

instance : nonemptyToPER.Faithful where
  map_injective h := by
    apply ObjectProperty.hom_ext
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    have hx := congrFun (congrArg (fun q => q.fn) h) ⟨x, by change x = x; rfl⟩
    exact congrArg Subtype.val hx

instance : nonemptyToPER.Full where
  map_surjective f := ⟨{ hom := TypeCat.ofHom (fun x => (f.fn ⟨x, by change x = x; rfl⟩).val) }, by cases f; rfl⟩

def pointedToPER : Pointed ⥤ Silmaril.Formats.PER.Category.Obj where
  obj X := Silmaril.Formats.PER.Category.equalityPER X.X
  map f :=
    { fn := fun x => ⟨f.toFun x.val, by change f.toFun x.val = f.toFun x.val; rfl⟩
      respects := by intro x y h; change f.toFun x.val = f.toFun y.val; exact congrArg f.toFun h }
  map_id := by intro X; cases X; rfl
  map_comp := by intro X Y Z f g; cases X; cases Y; cases Z; cases f; cases g; rfl

instance : pointedToPER.Faithful where
  map_injective h := by
    apply Pointed.Hom.ext
    funext x
    have hx := congrFun (congrArg (fun q => q.fn) h) ⟨x, by change x = x; rfl⟩
    exact congrArg Subtype.val hx

noncomputable def partialFunToPER : PartialFun ⥤ Silmaril.Formats.PER.Category.Obj := partialFunToPointed ⋙ pointedToPER
instance : partialFunToPER.Faithful where
  map_injective h := (partialFunEquivPointed.functor).map_injective <| by
    apply Pointed.Hom.ext
    funext x
    have hx := congrFun (congrArg (fun q => q.fn) h) ⟨x, by change x = x; rfl⟩
    exact congrArg Subtype.val hx

theorem pointedToPER_map_range_iff {X Y : Pointed} (f : pointedToPER.obj X ⟶ pointedToPER.obj Y) :
    (∃ g : X ⟶ Y, pointedToPER.map g = f) ↔ (f.fn ⟨X.point, by change X.point = X.point; rfl⟩).val = Y.point := by
  constructor
  · rintro ⟨g, rfl⟩; exact g.map_point
  · intro hf
    let g : X ⟶ Y := { toFun := fun x => (f.fn ⟨x, by change x = x; rfl⟩).val, map_point := hf }
    exact ⟨g, by cases f; rfl⟩

theorem pointedToPER_not_full : ¬ pointedToPER.Full := by
  intro h
  let bad : pointedToPER.obj (Pointed.of (false : Bool)) ⟶ pointedToPER.obj (Pointed.of (false : Bool)) :=
    { fn := fun _ => ⟨true, rfl⟩, respects := by intro x y h; rfl }
  obtain ⟨g, hg⟩ := h.map_surjective bad
  have hs := pointedToPER_map_range_iff bad |>.mp ⟨g, hg⟩
  exact Bool.noConfusion hs

theorem trueConstant_not_strict :
    ¬ ((true : Bool) = false) := by
  intro h
  exact Bool.noConfusion h

end Silmaril.Proofs.Formats.PER.Category
