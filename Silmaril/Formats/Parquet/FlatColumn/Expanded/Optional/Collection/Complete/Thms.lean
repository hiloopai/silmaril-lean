module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Collection.Thms
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Thms
public import Silmaril.Formats.Parquet.PageBody.Collection.Complete.Thms
import Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Complete

/-! Completeness of the optional page reader.

`readOptionalV2_complete` assumes only that the caller's slice decoder `C` is
complete on an admission predicate (`Checked.CompleteOn`), and that the one
V2 value-suffix slice is admitted: it is the slice after the raw definition
prefix, under `v2Codec codecId isCompressed`. Under those premises every
`OptionalV2PageWith t` page is read. There is no premise of reader success.
With soundness this gives the exact characterization `readOptionalV2_iff`.

For the default `payload`, the contract holds for UNCOMPRESSED and LZ4_RAW
suffixes within the declared limits (`readOptionalV2_payload_iff`). That
covers the UNCOMPRESSED override (`is_compressed = false`) in a column of any
codec. Compressed GZIP, Snappy, ZSTD and legacy LZ4 suffixes have no
completeness contract here, and none is claimed. -/

public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded

open Silmaril.Formats.Compression
open Silmaril.Formats.Parquet.PageBody

/-- Under a slice-decoder completeness contract, every related optional page is read. -/
theorem readOptionalV2_complete {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {codecId : Int} {sizes : ScalarPage.Sizes} {counts : V2Counts} {isCompressed : Option Bool}
    {stored : List UInt8} {slots : List (Option Int32)}
    (admits : admit (limits.payloadBounds sizes (counts.repetitionBytes + counts.definitionBytes))
      (ScalarPage.v2Codec codecId isCompressed))
    (h : OptionalV2PageWith t codecId sizes counts isCompressed stored slots) :
    readOptionalV2 C limits codecId sizes counts isCompressed stored = .ok slots :=
  Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Complete.readOptionalV2_complete complete admits h

/-- Exact characterization under the completeness contract. -/
theorem readOptionalV2_iff {t : Lossless.Table Lossless.Bytes Int} {ε : Type} {C : Checked t ε}
    {admit : Payload.Bounds → Int → Prop} (complete : C.CompleteOn admit) {limits : ScalarPage.Limits}
    {codecId : Int} {sizes : ScalarPage.Sizes} {counts : V2Counts} {isCompressed : Option Bool}
    {stored : List UInt8} {slots : List (Option Int32)}
    (admits : admit (limits.payloadBounds sizes (counts.repetitionBytes + counts.definitionBytes))
      (ScalarPage.v2Codec codecId isCompressed)) :
    readOptionalV2 C limits codecId sizes counts isCompressed stored = .ok slots ↔
      OptionalV2PageWith t codecId sizes counts isCompressed stored slots :=
  ⟨readOptionalV2_sound C limits codecId sizes counts isCompressed stored, readOptionalV2_complete complete admits⟩

/-- The default dispatch is exact on pages within their limits whose suffix codec
is UNCOMPRESSED or LZ4_RAW. -/
theorem readOptionalV2_payload_iff {limits : ScalarPage.Limits} {codecId : Int} {sizes : ScalarPage.Sizes}
    {counts : V2Counts} {isCompressed : Option Bool} {stored : List UInt8} {slots : List (Option Int32)}
    (fits : Fits limits sizes)
    (codec : ScalarPage.v2Codec codecId isCompressed = 0 ∨ ScalarPage.v2Codec codecId isCompressed = 7) :
    readOptionalV2 payload limits codecId sizes counts isCompressed stored = .ok slots ↔
      OptionalV2PageWith table codecId sizes counts isCompressed stored slots :=
  readOptionalV2_iff payload_completeOn (Proofs.Formats.Parquet.FlatColumn.Expanded.Optional.Complete.payloadAdmits_of_fits fits codec)

/-- `is_compressed = false` selects UNCOMPRESSED for any column codec. -/
theorem v2Codec_uncompressed (codecId : Int) : ScalarPage.v2Codec codecId (some false) = 0 := rfl

end Silmaril.Formats.Parquet.FlatColumn.Expanded
