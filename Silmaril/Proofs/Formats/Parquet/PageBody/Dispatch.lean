module

public import Silmaril.Formats.Parquet.PageBody.Collection.Dispatch.Defs
public import Silmaril.Formats.Parquet.PageBody.Collection.Thms
public import Silmaril.Formats.Parquet.PageBody.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Zstd.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.PageBody.Dispatch

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.PageBody

theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {y : α} (h : x.mapError f = .ok y) :
    x = .ok y := by
  cases x <;> simp_all [Except.mapError]

theorem dispatch_sound (zstd : FlatColumn.Zstd.CompressionLimits) (lz4Budget : Nat) (bounds : Payload.Bounds)
    (codecId : Int) (input out : List UInt8) (h : dispatch zstd lz4Budget bounds codecId input = .ok out) :
    SliceWith table codecId bounds.compressedSize bounds.expectedSize input out := by
  unfold dispatch at h
  split at h
  · rename_i h6
    subst h6
    exact sliceWith_table_iff.mpr (zstdPayload_slice (FlatColumn.Zstd.decodePayload_sound (mapError_ok h)))
  · split at h
    · rename_i _ h5
      subst h5
      split at h
      · cases h
      · rename_i guard
        split at h
        · rename_i read
          split at h
          · rename_i len
            cases h
            exact sliceWith_table_iff.mpr (lz4Hadoop_slice read (by omega) len)
          · cases h
        · cases h
    · exact payload_sound bounds codecId input out (mapError_ok h)

end Silmaril.Proofs.Formats.Parquet.PageBody.Dispatch
