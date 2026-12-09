module

public import Silmaril.Formats.Parquet.PageBody.Collection.Body.Defs

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody.Body

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody

theorem map_mapError_ok {ε ε' α β : Type} {f : α → β} {g : ε → ε'} {x : Except ε α} {y : β}
    (h : (x.map f).mapError g = .ok y) : ∃ a, x = .ok a ∧ y = f a := by
  cases x <;> simp_all [Except.map, Except.mapError]

theorem bodyWith_sound {t : Lossless.Table Lossless.Bytes Int} {ε : Type} (C : Checked t ε)
    (limits : ScalarPage.Limits) (codecId : Int) (sizes : ScalarPage.Sizes) (version : ScalarPage.Version)
    (stored : List UInt8) {e : Expanded} (h : bodyWith C limits codecId sizes version stored = .ok e) :
    HoldsWith t codecId sizes version stored e := by
  cases version with
  | v1 definitionEncoding repetitionEncoding =>
    obtain ⟨body, dec, rfl⟩ := map_mapError_ok h
    have slice := C.sound _ _ _ _ dec
    simp only [ScalarPage.Limits.payloadBounds, Nat.sub_zero] at slice
    exact ⟨⟨definitionEncoding, repetitionEncoding, rfl⟩, slice⟩
  | v2 nulls rows repetitionBytes definitionBytes isCompressed =>
    simp only [bodyWith] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i extent len
        obtain ⟨values, dec, rfl⟩ := map_mapError_ok h
        have slice := C.sound _ _ _ _ dec
        simp only [ScalarPage.Limits.payloadBounds] at slice
        refine ⟨nulls, rows, repetitionBytes, definitionBytes, isCompressed, rfl, by omega, by omega,
          ?_, stored.drop (repetitionBytes + definitionBytes), (List.take_append_drop _ _).symm, slice⟩
        simp only [List.length_take]
        omega

end Silmaril.Proofs.Formats.Parquet.PageBody.Body
