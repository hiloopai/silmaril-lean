module

public import Silmaril.Formats.Compression.Lossless.Compose.Thms
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! The total full subcategory: its inclusion into lawful codes is full and
faithful, and its objects are exactly the lawful codes with a total code. -/

public section

namespace Silmaril.Formats.Compression.Lossless

open CategoryTheory

universe u

/-- The inclusion of total codes is full. -/
theorem totalCoded_full : LawfulCoded.TotalProp.{u}.ι.Full := inferInstance

/-- The inclusion of total codes is faithful. -/
theorem totalCoded_faithful : LawfulCoded.TotalProp.{u}.ι.Faithful := inferInstance

/-- A lawful code lies in the subcategory exactly when it extends to a total code. -/
theorem totalProp_iff (X : LawfulCoded.{u}) :
    LawfulCoded.TotalProp X ↔ ∃ T : TotalLossless X.Carrier, T.toLossless = X.code :=
  ⟨fun h => ⟨⟨X.code, h⟩, rfl⟩, fun ⟨T, h⟩ => (h ▸ T.total : X.code.rel.Total)⟩

end Silmaril.Formats.Compression.Lossless
