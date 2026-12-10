module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Schema.LeafCatalog.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Schema.LeafCatalog.Thms

/-! Executable regressions on stock SQLite 3.54.1 files. -/

namespace Silmaril.Formats.Sqlite.Schema.LeafCatalog

open Silmaril.SQLite.Relational.Resolved

private def strict : Bytes := ⟨include_bytes "data/strict.db"⟩
private def richer : Bytes := ⟨include_bytes "data/richer.db"⟩

private def generated : Bytes := ⟨include_bytes "data/generated.db"⟩

private def admitted := (inspect strict).result.toOption

#guard admitted.any fun a =>
  a.schema.entries == [⟨.table .table, "Ledger", "Ledger"⟩, ⟨.table .table, "Log", "Log"⟩] &&
  a.bindings.map (·.row.rootPage) == [2, 3] && a.snapshot.metadata.schemaCookie == 2

#guard admitted.any fun a => a.bindings.all fun b =>
  File.LeafCatalog.schema? b.table.name b.row.rootPage (List.ofFn b.readerColumn) == some b.row

-- Non-leading alias, explicit NOT NULL, compact REAL and STRICT ANY.
#guard admitted.any fun a => a.bindings.head?.any fun b =>
  b.alias?.map Fin.val == some 1 &&
  (b.table.primaryKey?.map fun k => k.positions.columns.map Fin.val) == some [1] &&
  (List.ofFn b.readerColumn).map (·.type) == [.text, .integer, .real, .any] &&
  (List.ofFn b.readerColumn).map (·.notNull) == [true, false, false, false]

#guard admitted.any fun a =>
  (a.snapshot.database 0 2).bind (fun t => t.get (-7)) ==
    some [.text "abc", .integer (-7), .real 0x4028000000000000, .text "000123"]

-- Verify the physical slots behind this logical read using the same leaf reader.
#guard (do
  let image ← File.parse? strict
  let [cell] ← (File.LeafCatalog.readLeaf image 2).toOption | none
  Record.decode? image.header.encoding cell.payload) ==
    some #[.text "abc", .null, .integer 12, .text "000123"]

-- Exercise the existing D2 projection. In Log the column named rowid
-- shadows that spelling only. The hidden integer key is still available.
private def spellings (b : Binding) : List Bool :=
  let d2 := Projection.toTableSchema b.table b.wf b.supported []
  ["id", "rowid", "_rowid_", "oid"].map d2.resolvesRowId

#guard admitted.any fun a =>
  a.bindings.map spellings == [[true, true, true, true], [false, false, true, true]] &&
  (a.snapshot.database 0 3).bind (fun t => t.get 1) == some [.integer 42, .blob (.ofList [128])]

-- Reject the entire richer catalog, including its otherwise supported first
-- table. Preserve the unmodified declarations, including an automatic index.
private def refused := inspect richer

#guard refused.source == richer && refused.result.toOption.isNone
private def retained? : Option (List (Int64 × Value)) := do
  let (enc, first) ← refused.catalogCursor?
  let mut cursor := first
  let mut rows := []
  for _ in [:4] do
    let some (key, record, next) ← cursor.next.toOption | none
    let fields ← record.values? enc
    let sql ← fields[4]?
    rows := (key, sql) :: rows
    cursor := next
  guard (← cursor.next.toOption).isNone
  return rows.reverse

#guard retained? == some [
  (1, .text "CREATE TABLE \"ok\"(\"x\" INT) STRICT"),
  (2, .text "CREATE TABLE t(a TEXT UNIQUE, b INT AS (length(a)) STORED) STRICT"),
  (3, .null), (4, .text "CREATE INDEX i ON t(lower(a) DESC) WHERE b>0")]

-- This one is physically packed but has unsupported stored-column DDL.
#guard match (inspect generated).result with
  | .error (.reader (.schema 2)) => true
  | _ => false

-- Exercise individual refusals independently of whole-file admission.
private def row (sql : String) : Integrity.SchemaRow := ⟨"table", "t", "t", 2, sql⟩

#guard (bind? (row "CREATE TABLE \"t\"(\"i\" INTEGER PRIMARY KEY DESC) STRICT")).isNone
#guard (bind? (row "CREATE TABLE \"t\"(\"i\" INTEGER PRIMARY KEY) STRICT, WITHOUT ROWID")).isNone
#guard (bind? (row "CREATE TABLE \"t\"(\"a\" INT, \"b\" INT AS (a) VIRTUAL) STRICT")).isNone
#guard (bind? (row "CREATE TABLE \"t\"(\"a\" INT, \"A\" INT) STRICT")).isNone
#guard (bind? (row "CREATE TABLE \"other\"(\"a\" INT) STRICT")).isNone
#guard ((inspect (.ofList [0])).catalogCursor? {}).isNone && (admit (.ofList [0])).toOption.isNone

end Silmaril.Formats.Sqlite.Schema.LeafCatalog
