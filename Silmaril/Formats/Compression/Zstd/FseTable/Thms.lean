module

public import Silmaril.Formats.Compression.Zstd.FseTable.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Unique
import Silmaril.Proofs.Formats.Compression.Zstd.FseTable.Complete

/-! # Exact normalized distributions and safe FSE transitions -/

public section

namespace Silmaril.Formats.Compression.Zstd.FseTable

/-- The accepted distribution fits the caps. The table follows the state
    walk, covers the entire state space, and has exact symbol multiplicities. -/
theorem build_sound {limits : Limits} {dist : Distribution} {table : Table}
    (success : build limits dist = .ok table) :
    dist.Valid limits ∧ TableWire dist table ∧ table.WellFormed dist :=
  Proofs.Formats.Compression.Zstd.FseTable.build_sound success

/-- Indexing the table agrees with the symbol placement and ordinal formula. -/
theorem row_agrees {dist : Distribution} {table : Table} {state : Nat} {row : Row}
    (wire : TableWire dist table) (lookup : table.rows[state]? = some row) :
    ∃ symbols symbol, LayoutWire dist symbols ∧ symbols[state]? = some symbol ∧
      row = rowFor dist symbols state symbol :=
  Proofs.Formats.Compression.Zstd.FseTable.row_agrees wire lookup

/-- A selected state, its symbol and every next state selected by its
    fixed-width bit field are within their respective bounds. -/
theorem state_bounds {dist : Distribution} {table : Table} {state extra : Nat} {row : Row}
    (wellFormed : table.WellFormed dist) (lookup : table.rows[state]? = some row)
    (field : extra < 2 ^ row.bits) :
    state < 2 ^ table.log ∧ row.symbol < dist.weights.length ∧ row.bits ≤ table.log ∧
      row.baseline + extra < 2 ^ table.log :=
  Proofs.Formats.Compression.Zstd.FseTable.state_bounds wellFormed lookup field

/-- The table size fits the caller's accuracy-log cap, intersected with 9. -/
theorem table_size_le {limits : Limits} {dist : Distribution} {table : Table}
    (success : build limits dist = .ok table) : table.rows.length ≤ 2 ^ limits.logCap :=
  Proofs.Formats.Compression.Zstd.FseTable.table_size_le success

/-- Predefined mode consumes no table bytes. The resulting table has the
    validated RFC distribution for the selected alphabet. -/
theorem selectPredefined_sound {limits : Limits} {alphabet : Alphabet} {mode : UInt8}
    {input rest : List UInt8} {table : Table}
    (success : selectPredefined limits alphabet mode input = .ok (table, rest)) :
    mode = 0 ∧ rest = input ∧ (predefined alphabet).Valid limits ∧
      TableWire (predefined alphabet) table ∧ table.WellFormed (predefined alphabet) :=
  Proofs.Formats.Compression.Zstd.FseTable.selectPredefined_sound success

/-- A distribution determines its decoding table: the spread lists states in
order, and each state has exactly one placement. -/
theorem TableWire.unique {dist : Distribution} {table table' : Table} (wire : TableWire dist table)
    (wire' : TableWire dist table') : table = table' :=
  Proofs.Formats.Compression.Zstd.FseTable.Unique.tableWire_unique wire wire'

/-- Completeness of `build`: a valid distribution and a well-formed table of
the relation are built exactly. -/
theorem build_complete {limits : Limits} {dist : Distribution} {table : Table}
    (valid : dist.Valid limits) (wire : TableWire dist table) (formed : table.WellFormed dist) :
    build limits dist = .ok table :=
  Proofs.Formats.Compression.Zstd.FseTable.Complete.build_complete valid wire formed

/-- Predefined mode selects the RFC table without consuming input. -/
theorem selectPredefined_complete {limits : Limits} {alphabet : Alphabet} {input : List UInt8}
    {table : Table} (valid : (predefined alphabet).Valid limits)
    (wire : TableWire (predefined alphabet) table)
    (formed : table.WellFormed (predefined alphabet)) :
    selectPredefined limits alphabet 0 input = .ok (table, input) :=
  Proofs.Formats.Compression.Zstd.FseTable.Complete.selectPredefined_complete valid wire formed

end Silmaril.Formats.Compression.Zstd.FseTable
