module

public import Silmaril.Formats.PER.Category.Defs

@[expose] public section

open CategoryTheory
open Silmaril.Formats

namespace Silmaril.Proofs.Formats.PER.Category

lemma nonemptyToPER_faithful :
    Functor.Faithful Silmaril.Formats.PER.Category.nonemptyToPER where
  map_injective h := by
    apply ObjectProperty.hom_ext
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    have hx := congrFun (congrArg (fun q => q.fn) h) ⟨x, by change x = x; rfl⟩
    exact congrArg Subtype.val hx

lemma nonemptyToPER_full :
    Functor.Full Silmaril.Formats.PER.Category.nonemptyToPER where
  map_surjective f := ⟨{ hom := TypeCat.ofHom (fun x => (f.fn ⟨x, by change x = x; rfl⟩).val) }, by cases f; rfl⟩

lemma pointedToPER_faithful :
    Functor.Faithful Silmaril.Formats.PER.Category.pointedToPER where
  map_injective h := by
    apply Pointed.Hom.ext
    funext x
    have hx := congrFun (congrArg (fun q => q.fn) h) ⟨x, by change x = x; rfl⟩
    exact congrArg Subtype.val hx

lemma partialFunToPER_faithful :
    Functor.Faithful Silmaril.Formats.PER.Category.partialFunToPER where
  map_injective h := (partialFunEquivPointed.functor).map_injective <| by
    apply Pointed.Hom.ext
    funext x
    have hx := congrFun (congrArg (fun q => q.fn) h) ⟨x, by change x = x; rfl⟩
    exact congrArg Subtype.val hx

lemma pointedToPER_map_range_iff {X Y : Pointed.{0}}
    (f : Silmaril.Formats.PER.Category.pointedToPER.obj X ⟶ Silmaril.Formats.PER.Category.pointedToPER.obj Y) :
    (∃ g : X ⟶ Y, Silmaril.Formats.PER.Category.pointedToPER.map g = f) ↔
      (f.fn ⟨X.point, by change X.point = X.point; rfl⟩).val = Y.point := by
  constructor
  · rintro ⟨g, rfl⟩; exact g.map_point
  · intro hf
    let g : X ⟶ Y := { toFun := fun x => (f.fn ⟨x, by change x = x; rfl⟩).val, map_point := hf }
    exact ⟨g, by cases f; rfl⟩

lemma pointedToPER_not_full : ¬ Functor.Full Silmaril.Formats.PER.Category.pointedToPER := by
  intro h
  let bad : Silmaril.Formats.PER.Category.pointedToPER.obj (Pointed.of (false : Bool)) ⟶
      Silmaril.Formats.PER.Category.pointedToPER.obj (Pointed.of (false : Bool)) :=
    { fn := fun _ => ⟨true, rfl⟩, respects := by intro x y h; rfl }
  obtain ⟨g, hg⟩ := h.map_surjective bad
  have hs := pointedToPER_map_range_iff bad |>.mp ⟨g, hg⟩
  exact Bool.noConfusion hs

end Silmaril.Proofs.Formats.PER.Category
