module

public import Silmaril.Formats.Compression.Zstd.FseTable.NCount.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.FseTable.NCount.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.FseTable.NCount.Unique
import Silmaril.Proofs.Formats.Compression.Zstd.FseTable.NCount.Complete

public section

namespace Silmaril.Formats.Compression.Zstd.FseTable.NCount

/-- The reader consumes exactly the bytes touched by the normalized fields,
    preserves their byte suffix, and validates the distribution and limits. -/
theorem read_sound {limits : Limits} {input : List UInt8} {result : Prefix}
    (success : read limits input = .ok result) : result.Valid limits input :=
  Proofs.Formats.Compression.Zstd.FseTable.NCount.read_sound success

/-- The constructed table denotes the exact transmitted distribution and
    retains the checked prefix and suffix. -/
theorem readTable_sound {limits : Limits} {input : List UInt8} {result : Prefix} {table : Table}
    (success : readTable limits input = .ok (result, table)) :
    result.Valid limits input ∧ TableWire result.distribution table ∧ table.WellFormed result.distribution :=
  Proofs.Formats.Compression.Zstd.FseTable.NCount.readTable_sound success

/-- A valid normalized-count prefix is determined by its input (limits may
differ): the accuracy log, the weights, the bits read, the bytes used and the
remainder. -/
theorem Prefix.Valid.unique {limits limits' : Limits} {input : List UInt8}
    {result result' : Prefix}
    (valid : result.Valid limits input) (valid' : result'.Valid limits' input) : result = result' :=
  Proofs.Formats.Compression.Zstd.FseTable.NCount.Unique.prefixWire_unique valid.1 valid'.1
    valid.2.1.1 valid'.2.1.1

/-- Completeness of `read`: a prefix of the relation within the reader's
byte, accuracy-log and symbol caps (`Prefix.Valid`) is read exactly. -/
theorem read_complete {limits : Limits} {input : List UInt8} {result : Prefix}
    (valid : result.Valid limits input) : read limits input = .ok result :=
  Proofs.Formats.Compression.Zstd.FseTable.NCount.Complete.read_complete valid

/-- Completeness of `readTable`: the prefix is read and its table built. -/
theorem readTable_complete {limits : Limits} {input : List UInt8} {result : Prefix}
    {table : FseTable.Table} (valid : result.Valid limits input)
    (wire : FseTable.TableWire result.distribution table)
    (formed : table.WellFormed result.distribution) :
    readTable limits input = .ok (result, table) :=
  Proofs.Formats.Compression.Zstd.FseTable.NCount.Complete.readTable_complete valid wire formed

end Silmaril.Formats.Compression.Zstd.FseTable.NCount
