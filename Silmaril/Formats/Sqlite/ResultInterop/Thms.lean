module

public import Silmaril.Formats.Sqlite.ResultInterop.Defs
import Silmaril.Proofs.Formats.Sqlite.ResultInterop.RoundTrip

public section

namespace Silmaril.Formats.Sqlite.ResultInterop

open Silmaril.Relational Silmaril.SQLite.Relational
open Silmaril.Formats.Arrow
open Silmaril.Formats.Relational.NamedTable.MixedIpc

/-- Exact admission of SQLite INTEGER or NULL into the signed Int32 slot. -/
theorem encodeInteger_ok_iff {value : SqlValue} {slot : Option Int32} :
    encodeInteger value = .ok slot ↔ (slot.map (SqlValue.integer ∘ Int32.toInt64)).getD .null = value :=
  Proofs.Formats.Sqlite.ResultInterop.encodeInteger_ok_iff

/-- A successfully encoded row recovers both original storage values in order.
Conversely, every pair meeting the projected nullability encodes from its decoded row. -/
theorem encodeRow_ok_iff {descriptor : Descriptor} {row : List SqlValue} {pair : Pair} :
    encodeRow descriptor row = .ok pair ↔
      checkNulls descriptor pair = .ok () ∧ decodeRow descriptor pair = row :=
  Proofs.Formats.Sqlite.ResultInterop.encodeRow_ok_iff

/-- The two conversions are exact inverses on success, including row order,
multiplicity and the distinction between NULL and an empty BLOB. -/
theorem toTable_ok_iff (descriptor : Descriptor) (source : List (List SqlValue))
    (table : Scan.Table descriptor.schema Cell) :
    toTable descriptor source = .ok table ↔ fromTable descriptor table = .ok source :=
  Proofs.Formats.Sqlite.ResultInterop.toTable_ok_iff descriptor source table

/-- The event observation has the exact projected schema and typed ordered
rows from the conversion, with a completed termination. -/
theorem collect_toArrow {descriptor : Descriptor} {rows : List (List SqlValue)}
    {table : Scan.Table descriptor.schema Cell} (ok : toTable descriptor rows = .ok table) :
    (toArrow descriptor rows).collect = .ok ⟨⟨descriptor.schema, table⟩, .eos⟩ :=
  Proofs.Formats.Sqlite.ResultInterop.collect_toArrow ok

/-- Successful conversion through Arrow events recovers the original result. -/
theorem fromArrow_toArrow {descriptor : Descriptor} {rows : List (List SqlValue)}
    {table : Scan.Table descriptor.schema Cell} (ok : toTable descriptor rows = .ok table) :
    fromArrow descriptor (toArrow descriptor rows) = .ok rows :=
  Proofs.Formats.Sqlite.ResultInterop.fromArrow_toArrow ok

end Silmaril.Formats.Sqlite.ResultInterop
