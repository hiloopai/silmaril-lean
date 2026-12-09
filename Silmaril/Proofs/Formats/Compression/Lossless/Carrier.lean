module

public import Silmaril.Formats.Compression.Lossless.Carrier.Defs
public import Silmaril.Formats.Compression.Lossless.Reindex.Thms
public import Mathlib.CategoryTheory.Functor.FullyFaithful

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Carrier

open CategoryTheory
open Silmaril.Formats.Compression.Lossless

universe u

theorem carrier_faithful {X Y : Coded.{u}} {f g : X ⟶ Y} (h : carrier.map f = carrier.map g) : f = g := by
  apply Coded.Hom.ext
  exact congrArg (fun h : X.Carrier ⟶ Y.Carrier => (ConcreteCategory.hom h : X.Carrier → Y.Carrier)) h

theorem fibre_faithful (α : Type u) : (fibre α).Faithful :=
  ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩

theorem fibre_image_iff {α : Type u} {R S : Fibre α} (g : (fibre α).obj R ⟶ (fibre α).obj S) :
    (g : Coded.Hom _ _).map = id ↔ ∃ h : R ⟶ S, (fibre α).map h = g := by
  constructor
  · intro hmap
    have le : (R : Rel α) ≤ S := by
      intro s x hx
      have := (g : Coded.Hom _ _).preserves s x hx
      rw [hmap] at this
      exact this
    exact ⟨homOfLE le, Coded.Hom.ext hmap.symm⟩
  · rintro ⟨h, rfl⟩
    rfl

theorem id_hom_iff {α : Type u} {R S : Rel α} :
    (∃ g : (⟨α, R⟩ : Coded.{u}) ⟶ ⟨α, S⟩, (g : Coded.Hom _ _).map = id) ↔ R ≤ S := by
  constructor
  · rintro ⟨g, hmap⟩ s x hx
    have := (g : Coded.Hom _ _).preserves s x hx
    rw [hmap] at this
    exact this
  · intro le
    exact ⟨⟨id, fun s x hx => le s x hx⟩, rfl⟩

theorem fibre_not_full : ¬ (fibre Bool).Full := by
  intro full
  let R : Fibre Bool := fun _ _ => False
  let g : (fibre Bool).obj R ⟶ (fibre Bool).obj R :=
    Coded.Hom.mk (X := (fibre Bool).obj R) (Y := (fibre Bool).obj R) not
      (fun _ _ h => (show False from h).elim)
  obtain ⟨h, hh⟩ := full.map_surjective g
  have := congrArg (fun k : (fibre Bool).obj R ⟶ (fibre Bool).obj R => (k : Coded.Hom _ _).map true) hh
  simp [fibre, g] at this

theorem below_obj {α : Type u} (B : Rel α) (R : Set.Iic B) : (below B).obj R = (fibre α).obj R.1 := rfl

theorem below_lawful {α : Type u} {B : Rel α} (lawful : B.Lawful) (R : Set.Iic B) :
    ((below B).obj R).Lawful := by
  intro x y s hx hy
  exact lawful (R.2 s x hx) (R.2 s y hy)

theorem below_faithful {α : Type u} (B : Rel α) : (below B).Faithful :=
  ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩

theorem push_lawful {X : Coded.{u}} {β : Type u} (f : X.Carrier → β) (lawful : X.Lawful) :
    (X.push f).Lawful := by
  apply Rel.push_lawful
  exact lawful

theorem hom_map_iff {X Y : Coded.{u}} (f : X.Carrier → Y.Carrier) :
    (∃ g : X ⟶ Y, (g : Coded.Hom _ _).map = f) ↔ Rel.push f X.rel ≤ Y.rel := by
  rw [Rel.push_le_iff]
  constructor
  · rintro ⟨g, rfl⟩; exact (g : Coded.Hom _ _).preserves
  · intro preserves; exact ⟨⟨f, preserves⟩, rfl⟩

end Silmaril.Proofs.Formats.Compression.Lossless.Carrier
