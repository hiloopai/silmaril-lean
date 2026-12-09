module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Collection.Complete.Thms

/-! Completeness in use: a read derived from the relation alone.

A GZIP (2) column page whose header says `is_compressed = false`. The stored
body is the raw level prefix `03 25` followed by the raw PLAIN region for
`5, -7, 9` (14 bytes, stored and expanded). The relation holds by the expanded
page fixture `mixed_nulls` and the identity slice of the default collection.
`readOptionalV2_payload_iff` then gives the default reader's result, without
running the reader. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.FlatColumn.Expanded.CompleteExamples

open Silmaril.Formats.Parquet.PageBody

/-- The raw PLAIN region for `5, -7, 9`. -/
def plainValues : List UInt8 := [0x05, 0x00, 0x00, 0x00, 0xF9, 0xFF, 0xFF, 0xFF, 0x09, 0x00, 0x00, 0x00]

/-- The stored page body: raw levels, then raw values. -/
def stored : List UInt8 := [0x03, 0x25] ++ plainValues

/-- Limits large enough for the example. -/
def limits : ScalarPage.Limits := ⟨1024, 1024, ⟨64, 64⟩, 1024⟩

/-- The page counts: 6 values, 3 nulls, 6 rows, no repetition bytes, 2 definition bytes. -/
def counts : V2Counts := ⟨6, 3, 6, 0, 2⟩

/-- The relation, from the expanded fixture and the identity slice. -/
theorem page :
    OptionalV2PageWith table 2 ⟨14, 14⟩ counts (some false) stored [some 5, none, some (-7), none, none, some 9] :=
  ⟨[0x03, 0x25], plainValues,
    ⟨3, 6, 0, 2, some false, rfl, by decide, by decide, rfl, plainValues, rfl,
      ⟨rfl, rfl, table_admits_identity plainValues⟩⟩,
    mixed_nulls⟩

/-- The default reader accepts it, by completeness. -/
theorem read :
    readOptionalV2 payload limits 2 ⟨14, 14⟩ counts (some false) stored =
      .ok [some 5, none, some (-7), none, none, some 9] :=
  (readOptionalV2_payload_iff ⟨by decide, by decide⟩ (.inl (v2Codec_uncompressed 2))).mpr page

end Silmaril.Formats.Parquet.FlatColumn.Expanded.CompleteExamples
