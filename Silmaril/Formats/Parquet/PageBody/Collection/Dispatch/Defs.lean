module

public import Silmaril.Formats.Parquet.PageBody.Collection.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Zstd.Defs
public import Silmaril.Formats.Compression.Lz4Hadoop.Defs

/-! # A checked dispatch for every supported Parquet codec

`dispatch zstd lz4Budget` decodes one exact codec slice under the declared
sizes and limits. It reuses the existing checked readers, unchanged:

- ZSTD (6): `FlatColumn.Zstd.decodePayload`, the current codec-6 slice
  decoder. It checks one dictionary-free frame at the configured window and
  command limits, and does the exact size checks.
- Legacy LZ4 (5): `Lz4Hadoop.decode` under `lz4Budget`, after the payload
  decoder's limit and exact-extent checks, followed by the exact output-length
  check.
- Every other id: `Payload.decode`, which succeeds on UNCOMPRESSED (0),
  SNAPPY (1), GZIP (2) and LZ4_RAW (7) and rejects LZO, Brotli and unknown ids.

Errors keep their source (`DispatchError`). Soundness against the default
collection `PageBody.table` is `Thms.dispatch_sound`. Completeness is not
claimed. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.PageBody

open Silmaril.Formats.Compression

/-- Errors of the dispatch, by source. -/
inductive DispatchError where
  | payload (reason : Payload.Error)
  | zstd (reason : FlatColumn.Zstd.Error)
  | lz4 (reason : Lz4Hadoop.Error)
  | lz4Size
  deriving Repr

/-- Decode one exact slice of a supported codec with the existing readers. -/
def dispatch (zstd : FlatColumn.Zstd.CompressionLimits) (lz4Budget : Nat) (bounds : Payload.Bounds)
    (codecId : Int) (input : List UInt8) : Except DispatchError (List UInt8) :=
  if codecId = 6 then (FlatColumn.Zstd.decodePayload zstd bounds 6 input).mapError .zstd
  else if codecId = 5 then
    if bounds.compressedLimit < bounds.compressedSize ∨ bounds.outputLimit < bounds.expectedSize ∨
        input.length ≠ bounds.compressedSize then .error .lz4Size
    else
      match Lz4Hadoop.decode lz4Budget input with
      | .ok out => if out.length = bounds.expectedSize then .ok out else .error .lz4Size
      | .error e => .error (.lz4 e)
  else (Payload.decode bounds codecId input).mapError .payload

end Silmaril.Formats.Parquet.PageBody
