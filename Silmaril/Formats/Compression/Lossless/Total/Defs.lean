module

public import Silmaril.Formats.Compression.Lossless.Compose.Defs
public import Silmaril.Formats.Compression.Lossless.Parser.Defs
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Total lossless codes

`TotalLossless α` extends `Lossless α` with **domain coverage**: every
plaintext has at least one stored form. This is a property of the relation, not
a total decoder. Arbitrary stored bytes still need not decode.

- Composition keeps totality, so total byte endocodecs form a monoid acting on
  total codes, with the same conventions as `Lossless`: `C * D` is `D` first,
  then `C`, and `C • L = L.andThen C`.
- `TotalCoded` is the full subcategory of `LawfulCoded` on objects whose code
  is total. Morphisms are the same encoding-preserving maps, and the inclusion
  is full and faithful (Mathlib's `ObjectProperty.ι`). -/

@[expose] public section

namespace Silmaril.Formats.Compression

open CategoryTheory

universe u

/-- A lawful code in which every plaintext has a stored form. -/
structure TotalLossless (α : Type u) extends Lossless α where
  total : toLossless.rel.Total

namespace TotalLossless

open Lossless

variable {α : Type u}

@[ext] theorem ext {L M : TotalLossless α} (h : L.rel = M.rel) : L = M := by
  obtain ⟨⟨_, _⟩, _⟩ := L
  obtain ⟨⟨_, _⟩, _⟩ := M
  cases h
  rfl

/-- The identity total byte code. -/
def identity : TotalLossless Bytes := ⟨Lossless.identity, fun x => ⟨x, rfl⟩⟩

/-- Sequential composition keeps totality. -/
def andThen (L : TotalLossless α) (C : TotalLossless Bytes) : TotalLossless α :=
  ⟨L.toLossless.andThen C.toLossless, fun x => by
    obtain ⟨mid, hr⟩ := L.total x
    obtain ⟨stored, hc⟩ := C.total mid
    exact ⟨stored, mid, hc, hr⟩⟩

instance : Mul (TotalLossless Bytes) := ⟨fun C D => D.andThen C⟩

instance : One (TotalLossless Bytes) := ⟨identity⟩

instance : SMul (TotalLossless Bytes) (TotalLossless α) := ⟨fun C L => L.andThen C⟩

end TotalLossless

namespace Lossless

/-- Objects whose code is total. -/
def LawfulCoded.TotalProp : ObjectProperty LawfulCoded.{u} := fun X => X.code.rel.Total

/-- The full subcategory of lawful codes that are total. -/
abbrev TotalCoded : Type (u + 1) := LawfulCoded.TotalProp.{u}.FullSubcategory

/-- The total code of an object of the subcategory. -/
def TotalCoded.code (X : TotalCoded.{u}) : TotalLossless X.obj.Carrier := ⟨X.obj.code, X.property⟩

end Lossless

end Silmaril.Formats.Compression
