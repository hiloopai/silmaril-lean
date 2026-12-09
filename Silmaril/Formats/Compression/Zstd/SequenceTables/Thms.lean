module

public import Silmaril.Formats.Compression.Zstd.SequenceTables.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Unique
import Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Complete

public section

namespace Silmaril.Formats.Compression.Zstd.SequenceTables

/-- Resolving one mode consumes its exact description and leaves the suffix intact. -/
theorem resolveTable_sound {alphabet : FseTable.Alphabet} {mode : Nat}
    {input rest : List UInt8} {table : Table}
    (success : resolveTable alphabet mode input = .ok (table, rest)) :
    ∃ used, input = used ++ rest ∧ TableWire alphabet mode used rest table :=
  Proofs.Formats.Compression.Zstd.SequenceTables.resolveTable_sound success

/-- A table reader with exact prefix contracts gives the same section bounds
    and byte partition for its admissible table modes. -/
theorem resolveUsing_sound {ε : Type} {translate : Error → ε}
    {readTable : FseTable.Alphabet → Nat → List UInt8 → Except ε (Table × List UInt8)}
    {relation : TableRelation} {limits : Limits} {input : List UInt8} {result : Section}
    (table_sound : ∀ {alphabet mode input rest table},
      readTable alphabet mode input = .ok (table, rest) →
        ∃ used, input = used ++ rest ∧ relation alphabet mode used rest table)
    (success : resolveUsing translate readTable limits input = .ok result) :
    input.length ≤ limits.inputBytes ∧ result.count ≤ limits.sequences ∧
      SectionLayout relation input result :=
  Proofs.Formats.Compression.Zstd.SequenceTables.resolveUsing_sound table_sound success

/-- The caller's caps hold and each table description occupies its exact
    slice in the input. The suffix is the entire remaining bitstream. -/
theorem resolve_sound {limits : Limits} {input : List UInt8} {result : Section}
    (success : resolve limits input = .ok result) :
    input.length ≤ limits.inputBytes ∧ result.count ≤ limits.sequences ∧ SectionWire input result :=
  Proofs.Formats.Compression.Zstd.SequenceTables.resolve_sound success

/-- Every resolved FSE row stays within its alphabet and table. A value read
    at the row's bit width selects a next state in the same table. -/
theorem fse_state_bounds {alphabet : FseTable.Alphabet} {mode state extra : Nat}
    {used rest : List UInt8} {table : FseTable.Table} {row : FseTable.Row}
    (wire : TableWire alphabet mode used rest (.fse table))
    (lookup : table.rows[state]? = some row) (field : extra < 2 ^ row.bits) :
    table.log ≤ (tableLimits alphabet).accuracyLog ∧ state < 2 ^ table.log ∧
      row.symbol < (tableLimits alphabet).symbols ∧ row.bits ≤ table.log ∧
      row.baseline + extra < 2 ^ table.log :=
  Proofs.Formats.Compression.Zstd.SequenceTables.fse_state_bounds wire lookup field

/-- Dropping just the header and table bytes recovers the unread stream. -/
theorem suffix_exact {input : List UInt8} {result : Section} (wire : SectionWire input result) :
    input.drop (input.length - result.bitstream.length) = result.bitstream :=
  Proofs.Formats.Compression.Zstd.SequenceTables.suffix_exact wire

/-- A sequence count is a determined prefix of its bytes. -/
theorem SequenceCountWire.unique {encoded encoded' rest rest' : List UInt8} {count count' : Nat}
    (wire : LiteralBlock.SequenceCountWire encoded count)
    (wire' : LiteralBlock.SequenceCountWire encoded' count')
    (same : encoded ++ rest = encoded' ++ rest') :
    encoded = encoded' ∧ count = count' ∧ rest = rest' :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Unique.count_unique wire wire' same

/-- In a given mode, a table description (predefined, RLE byte, or
transmitted normalized counts) is a determined prefix and fixes the table. -/
theorem TableWire.unique {alphabet : FseTable.Alphabet} {mode : Nat}
    {used used' rest rest' : List UInt8} {table table' : Table}
    (wire : TableWire alphabet mode used rest table)
    (wire' : TableWire alphabet mode used' rest' table') (same : used ++ rest = used' ++ rest') :
    used = used' ∧ rest = rest' ∧ table = table' :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Unique.tableWire_unique wire wire' same

/-- For a table relation whose descriptions are determined prefixes, the
section layout (empty, or count, mode, three tables and the reverse
bitstream) is determined by its bytes. -/
theorem SectionLayout.unique_of {relation : TableRelation}
    (determinate : ∀ alphabet mode used used' rest rest' table table',
      relation alphabet mode used rest table → relation alphabet mode used' rest' table' →
      used ++ rest = used' ++ rest' → used = used' ∧ rest = rest' ∧ table = table')
    {input : List UInt8} {result result' : Section}
    (wire : SectionLayout relation input result) (wire' : SectionLayout relation input result') :
    result = result' :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Unique.layout_unique determinate wire wire'

/-- Predefined, RLE and transmitted descriptions of the relation are read
exactly, leaving the suffix. -/
theorem resolveTable_complete {alphabet : FseTable.Alphabet} {mode : Nat}
    {used rest : List UInt8} {table : Table} (wire : TableWire alphabet mode used rest table) :
    resolveTable alphabet mode (used ++ rest) = .ok (table, rest) :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Complete.resolveTable_complete wire

/-- The section resolver accepts every layout of the relation within the
byte cap `limits.inputBytes` and the count cap `limits.sequences`, given a
table reader complete for the table relation. -/
theorem resolveUsing_complete {ε : Type} {translate : Error → ε}
    {readTable : FseTable.Alphabet → Nat → List UInt8 → Except ε (Table × List UInt8)}
    {relation : TableRelation}
    (tables : ∀ alphabet mode used rest table, relation alphabet mode used rest table →
      readTable alphabet mode (used ++ rest) = .ok (table, rest))
    {limits : Limits} {input : List UInt8} {result : Section}
    (layout : SectionLayout relation input result) (inputFits : input.length ≤ limits.inputBytes)
    (countFits : result.count ≤ limits.sequences) :
    resolveUsing translate readTable limits input = .ok result :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Complete.resolveUsing_complete tables layout
    inputFits countFits

/-- The standalone resolver accepts every section of the relation within its
byte and count caps. -/
theorem resolve_complete {limits : Limits} {input : List UInt8} {result : Section}
    (wire : SectionWire input result) (inputFits : input.length ≤ limits.inputBytes)
    (countFits : result.count ≤ limits.sequences) :
    resolve limits input = .ok result :=
  Proofs.Formats.Compression.Zstd.SequenceTables.Complete.resolve_complete wire inputFits
    countFits

end Silmaril.Formats.Compression.Zstd.SequenceTables
