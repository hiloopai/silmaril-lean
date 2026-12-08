module

public import Silmaril.Formats.Compression.Lossless.Reindex.Defs
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.Interval.Set.Defs

/-! # The raw carrier-varying category of relations

**Raw layer.** Objects carry an arbitrary relation `Rel α`, which may be
ambiguous (not lawful). The category of lawful bundled codes is
`LawfulCoded` (`Lossless/Parser`), with objects `⟨α, Lossless α⟩`. It is the
full subcategory of `Coded` on lawful objects: `LawfulCoded.toCoded` is full
and faithful, and `toCoded_lawful_iff` identifies its image. `TotalCoded`
(`Lossless/Total`) further restricts to total codes.

Distinct from `NamedFamily`, which fixes byte plaintexts and varies names.

An object `Coded` is a plaintext type with a relation on it, `⟨α, R : Rel α⟩`.
A morphism `⟨α, R⟩ ⟶ ⟨β, S⟩` is a plaintext map `f : α → β` that keeps the
encoded bytes unchanged: `R stored x → S stored (f x)` (`Rel.Preserves`).

- `carrier` is the forgetful functor to `Type u`.
- `Coded.Lawful X` says the object's relation is lawful.
- `X.push f` pushes an object forward along any plaintext map, with the
  canonical morphism `X.toPush f`. Pushforward keeps lawfulness.
- `fibre α` embeds the inclusion poset of relations on a fixed `α` (`Fibre α`)
  by identity-carrier maps. Its image is the fibre of `carrier` over `id_α`:
  the morphisms whose map is the identity. It is faithful and not full: maps
  other than the identity can also preserve an encoding.
- `below B` embeds the complete lattice `Set.Iic B` through the fibre. When
  `B` is lawful, every object it reaches is lawful. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

open CategoryTheory

universe u

/-- Raw: a plaintext type with a relation on it, possibly ambiguous. Lawful codes are `LawfulCoded`. -/
structure Coded where
  Carrier : Type u
  rel : Rel Carrier

/-- A plaintext map that keeps encoded bytes unchanged. -/
structure Coded.Hom (X Y : Coded.{u}) where
  map : X.Carrier → Y.Carrier
  preserves : Rel.Preserves map X.rel Y.rel

@[ext] theorem Coded.Hom.ext {X Y : Coded.{u}} {f g : Coded.Hom X Y} (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category Coded.{u} where
  Hom := Coded.Hom
  id X := ⟨id, fun _ _ h => h⟩
  comp f g := ⟨g.map ∘ f.map, fun s x h => g.preserves _ _ (f.preserves s x h)⟩

/-- The object's relation is lawful. -/
def Coded.Lawful (X : Coded.{u}) : Prop := X.rel.Lawful

/-- The forgetful functor to plaintext types. -/
def carrier : Coded.{u} ⥤ Type u where
  obj X := X.Carrier
  map f := TypeCat.ofHom (f : Coded.Hom _ _).map

/-- Push an object forward along a plaintext map. -/
def Coded.push (X : Coded.{u}) {β : Type u} (f : X.Carrier → β) : Coded.{u} := ⟨β, Rel.push f X.rel⟩

/-- The canonical morphism to the pushforward. -/
def Coded.toPush (X : Coded.{u}) {β : Type u} (f : X.Carrier → β) : X ⟶ X.push f :=
  ⟨f, fun _ x h => ⟨x, h, rfl⟩⟩

/-- Relations on a fixed plaintext type, as an inclusion poset (a type synonym,
so that the preorder category applies rather than the pointwise one). -/
def Fibre (α : Type u) : Type u := Rel α

instance (α : Type u) : PartialOrder (Fibre α) := inferInstanceAs (PartialOrder (Rel α))

/-- Identity-carrier embedding of the inclusion poset on `α`. -/
def fibre (α : Type u) : Fibre α ⥤ Coded.{u} where
  obj R := ⟨α, R⟩
  map {R S} h := ⟨id, fun s x hx => (leOfHom h : (R : Rel α) ≤ S) s x hx⟩

/-- The complete lattice below `B`, embedded through the fibre. -/
def below {α : Type u} (B : Rel α) : Set.Iic B ⥤ Coded.{u} where
  obj R := ⟨α, R.1⟩
  map {R S} h := ⟨id, fun s x hx => (leOfHom h : R ≤ S) s x hx⟩

end Silmaril.Formats.Compression.Lossless
