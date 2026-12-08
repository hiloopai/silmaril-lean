module

public import Silmaril.Formats.Parquet.PageBody.Collection.Dispatch.Defs
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms
import Silmaril.Proofs.Formats.Parquet.PageBody.Dispatch

/-! The dispatch is sound for the default collection, at the declared sizes,
for every codec id. It is literally the existing readers. ZSTD goes through
`FlatColumn.Zstd.decodePayload` unchanged, so the current ZSTD decoder is not
narrowed. Ids other than 5 and 6 go through `Payload.decode` unchanged.
Completeness is not claimed. -/

public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- Every dispatch success is a slice of the default collection at the declared sizes. -/
theorem dispatch_sound (zstd : FlatColumn.Zstd.CompressionLimits) (lz4Budget : Nat) (bounds : Payload.Bounds)
    (codecId : Int) (input out : List UInt8) (h : dispatch zstd lz4Budget bounds codecId input = .ok out) :
    SliceWith table codecId bounds.compressedSize bounds.expectedSize input out :=
  Proofs.Formats.Parquet.PageBody.Dispatch.dispatch_sound zstd lz4Budget bounds codecId input out h

/-- The dispatch as a checked implementation for the default collection. -/
def checked (zstd : FlatColumn.Zstd.CompressionLimits) (lz4Budget : Nat) : Checked table DispatchError :=
  ⟨dispatch zstd lz4Budget, dispatch_sound zstd lz4Budget⟩

/-- ZSTD is the existing codec-6 slice decoder. -/
theorem dispatch_zstd (zstd : FlatColumn.Zstd.CompressionLimits) (lz4Budget : Nat) (bounds : Payload.Bounds)
    (input : List UInt8) :
    dispatch zstd lz4Budget bounds 6 input = (FlatColumn.Zstd.decodePayload zstd bounds 6 input).mapError .zstd := by
  simp [dispatch]

/-- Ids other than 5 and 6 are the existing payload decoder. -/
theorem dispatch_other (zstd : FlatColumn.Zstd.CompressionLimits) (lz4Budget : Nat) (bounds : Payload.Bounds)
    {codecId : Int} (h5 : codecId ≠ 5) (h6 : codecId ≠ 6) (input : List UInt8) :
    dispatch zstd lz4Budget bounds codecId input = (Payload.decode bounds codecId input).mapError .payload := by
  simp [dispatch, h5, h6]

end Silmaril.Formats.Parquet.PageBody
