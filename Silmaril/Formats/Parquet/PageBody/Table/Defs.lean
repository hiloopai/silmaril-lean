module

public import Silmaril.Formats.Parquet.PageBody.Defs
public import Silmaril.Formats.Compression.Lossless.Defs

/-! Parquet codec ids as a finite codec table.

`table` binds each Parquet footer codec id that `PageBody.Expands` specifies to
that decoder-independent extension:

| id | codec | extension |
| --- | --- | --- |
| 0 | UNCOMPRESSED | identity |
| 1 | SNAPPY | `Snappy.Wire.Decodes` |
| 2 | GZIP | `ContainerSpec.GzipFile` |
| 5 | legacy LZ4 | `Lz4Hadoop.Frames` |
| 6 | ZSTD | `Zstd.Format.Decodes` (one frame, no dictionary) |
| 7 | LZ4_RAW | `Lz4Raw.Wire` with `Lz4Raw.Denotes` |

LZO (3) and Brotli (4) are missing (`none`), not empty. `gzipZstd` is the
scoped table with only GZIP and ZSTD; `gzipZstd_le` shows it is included in
`table`. The page-body relation reads its codec-covered slices through
`table` (`codecSlice_iff`), including the V2 value suffix under codec 0 when
`is_compressed` is false. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- The specified codecs' extensions, by Thrift codec id. -/
def binding (id : Int) : Option Lossless.Extension :=
  match Payload.Codec.ofId id with
  | some .uncompressed => some (Expands .uncompressed)
  | some .snappy => some (Expands .snappy)
  | some .gzip => some (Expands .gzip)
  | some .lz4 => some (Expands .lz4)
  | some .zstd => some (Expands .zstd)
  | some .lz4Raw => some (Expands .lz4Raw)
  | _ => none

/-- All Parquet codecs with an independent page-body specification. -/
def table : Lossless.Table Lossless.Bytes Int where
  bindings := binding
  support := [0, 1, 2, 5, 6, 7]
  supported id h := by
    unfold binding at h
    split at h <;> simp_all <;>
      rename_i found <;> unfold Payload.Codec.ofId at found <;> split at found <;> simp_all

/-- The scoped table: GZIP (2) and ZSTD (6) only. -/
def gzipZstd : Lossless.Table Lossless.Bytes Int where
  bindings id :=
    if id = Payload.Codec.gzip.id then some (Expands .gzip)
    else if id = Payload.Codec.zstd.id then some (Expands .zstd)
    else none
  support := [2, 6]
  supported id h := by
    split at h
    · simp_all [Payload.Codec.id]
    · split at h
      · simp_all [Payload.Codec.id]
      · simp at h

end Silmaril.Formats.Parquet.PageBody
