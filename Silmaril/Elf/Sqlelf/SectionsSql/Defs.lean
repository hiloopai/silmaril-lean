module

public import Silmaril.Elf.Sqlelf.Sections.Defs
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Defs

/-! # SQLELF `elf_sections` as a checked SQLite table

This module feeds `elf_sections` rows into the D2 SQLite catalog model
(`Silmaril.SQLite.Relational`). It is additive: `Silmaril.Elf.Sqlelf.Sections` and the
`Relations E` API are unchanged and know nothing about SQL values.

SQLELF `b6546b0` with its default `--cache-flag ALL` materializes the table with
`CREATE TABLE elf_sections AS SELECT * FROM raw_elf_sections` in the main schema of an in-memory
database. On the pinned run (`docs/projects/sqlelf.md`) SQLite reports the columns `path`, `name`,
`offset`, `size`, `type` and `content`, in that order, each with no declared type (BLOB
affinity), no `NOT NULL`, no key and no default. It is an ordinary rowid table whose rowids are
`1, 2, …` in generator order. `schema` is that declaration.

The cells are lossless: `path`, `name` and `type` are UTF-8 `TEXT`, `content` is a `BLOB` of the
same bytes, and `offset` and `size` are `INTEGER`. SQLite integers are signed 64-bit, so a value of
`2 ^ 63` or more has no cell. Upstream raises `OverflowError` and creates no table. Here the outcome
is `overflow`, naming the first offending row and column. No value is truncated or wrapped and no
row is dropped. A table of `2 ^ 63` rows or more would exhaust the rowids and is also `overflow`.

`ofBlob` is the end-to-end entry point from file bytes. Its outcomes keep `invalid` bytes,
`unsupported` files and `overflow` apart from each other and from a `table`, which can have zero
rows. Only a `table` gives a `Snapshot`. The snapshot can be queried with the existing D3 executor
`Silmaril.SQLite.Relational.CatalogExecutor.execute`, for example with `pointRead`.
-/

@[expose] public section
namespace Silmaril.Elf.Sqlelf.SectionsSql

open Silmaril.SQLite.Relational
open Silmaril.X86.Link (Blob)

/-- The upstream table name, `elf_sections`. -/
def tableName : String := Schema.sections.tableName

/-- The upstream column names, in declaration order. -/
def columnName : Fin 6 → String
  | 0 => "path"
  | 1 => "name"
  | 2 => "offset"
  | 3 => "size"
  | 4 => "type"
  | 5 => "content"

/-- The declared type of every column: no type name, hence BLOB affinity and no conversion. -/
def columnType : DeclaredColumnType Affinity .dynamic :=
  .dynamic none (Affinity.ofDeclaredType none)

/-- The table has no generated columns or `CHECK` constraints, so it has no expressions. -/
abbrev Expr := Empty

/-- The `elf_sections` declaration that SQLELF's `CREATE TABLE … AS SELECT` produces. -/
def schema : TableSchema Affinity Expr where
  mode := .dynamic
  width := 6
  column i := { name := columnName i, type := columnType }
  uniqueNames := by decide
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial

/-- The checked tables over `schema`. Validity does not depend on `sem`: the schema has no
expressions or keys. -/
abbrev Table (sem : TableSemantics SqlValue Affinity Expr) :=
  CheckedTable ValueModel.sqlValue sem schema

/-- A table semantics for `schema`. Any other choice gives the same checked tables, since the
schema has no expressions and no keys to compare. -/
def semantics : TableSemantics SqlValue Affinity Expr where
  evalGenerated e _ := e.elim
  evalCheck e _ := e.elim
  keyEqual _ _ a b := decide (a = b)
  foreignEqual _ _ a b := decide (a = b)

/-- A natural number as a SQLite `INTEGER`, when it is below `2 ^ 63`. -/
def sqlInt? (n : Nat) : Option Int64 :=
  if n < 2 ^ 63 then some (Int64.ofNat n) else none

/-- Why a list of rows has no SQLite table. -/
inductive Overflow where
  /-- Row `row` (from 0) has `value` in integer column `column`, which is `2 ^ 63` or more. -/
  | cell (row : Nat) (column : Fin 6) (value : Nat)
  /-- There are `count ≥ 2 ^ 63` rows, more than the rowids `1 … 2 ^ 63 - 1`. -/
  | rowCount (count : Nat)
  deriving DecidableEq, Repr

/-- A string as UTF-8 `TEXT`. -/
def text (s : String) : SqlValue := .text (.utf8 s)

/-- The cells of a row whose integers have been range checked. -/
def cells (r : SectionRow) (offset size : Int64) : Fin 6 → SqlValue
  | 0 => text r.path
  | 1 => text r.name
  | 2 => .integer offset
  | 3 => .integer size
  | 4 => text r.type
  | 5 => .blob r.content

/-- `v` are the cells of `r`: its integers are the same numbers, and every other field is
carried unchanged. -/
def Encodes (r : SectionRow) (v : Fin 6 → SqlValue) : Prop :=
  ∃ offset size : Int64,
    offset.toInt = r.offset ∧ size.toInt = r.size ∧ v = cells r offset size

/-- UTF-8 `TEXT` back to a string. -/
def text? : SqlValue → Option String
  | .text ⟨.utf8, bytes⟩ => String.fromUTF8? bytes
  | _ => none

/-- A nonnegative `INTEGER` back to a natural number. -/
def nat? : SqlValue → Option Nat
  | .integer x => if 0 ≤ x.toInt then some x.toInt.toNat else none
  | _ => none

/-- A `BLOB` back to its bytes. -/
def blob? : SqlValue → Option ByteArray
  | .blob bytes => some bytes
  | _ => none

/-- Read a row back from its cells. `Encodes.decodeRow` shows this inverts the encoding. -/
def decodeRow (v : Fin 6 → SqlValue) : Option SectionRow := do
  pure ⟨← text? (v 0), ← text? (v 1), ← nat? (v 2), ← nat? (v 3), ← text? (v 4),
    ← blob? (v 5)⟩

/-- The cells of row number `index`, or the first integer column out of range. -/
def encodeRow (index : Nat) (r : SectionRow) : Except Overflow (Fin 6 → SqlValue) :=
  match sqlInt? r.offset, sqlInt? r.size with
  | some offset, some size => .ok (cells r offset size)
  | none, _ => .error (.cell index 2 r.offset)
  | some _, none => .error (.cell index 3 r.size)

/-- A table row with rowid `id` and the given cells. Every cell has BLOB affinity, so the value
is stored unchanged. -/
def tableRow (id : Int64) (values : Fin 6 → SqlValue) : TableRow ValueModel.sqlValue schema :=
  TableRow.ofCells (schema := schema) id fun i => ⟨values i, rfl⟩

/-- Rows numbered from `index`, with rowid `index + 1`, stopping at the first overflow. -/
def encodeFrom (index : Nat) : List SectionRow →
    Except Overflow (List (TableRow ValueModel.sqlValue schema))
  | [] => .ok []
  | r :: rs => do
    let values ← encodeRow index r
    let rest ← encodeFrom (index + 1) rs
    pure (tableRow (Int64.ofNat (index + 1)) values :: rest)

/-- The table of a list of `elf_sections` rows, in order. -/
def ofRows (sem : TableSemantics SqlValue Affinity Expr) (rows : List SectionRow) :
    Except Overflow (Table sem) :=
  if rows.length < 2 ^ 63 then
    match encodeFrom 0 rows with
    | .error e => .error e
    | .ok trs =>
      match CheckedTable.check (sem := sem) trs with
      | some t => .ok t
      -- Unreachable: the rows are valid once the counts are in range (`ofRows_isOk_iff`).
      | none => .error (.rowCount rows.length)
  else .error (.rowCount rows.length)

/-- The table of a schema-indexed `elf_sections` wrapper. -/
def ofTable (sem : TableSemantics SqlValue Affinity Expr) {I : Type} (t : SectionsTable I) :
    Except Overflow (Table sem) :=
  ofRows sem t.rows

/-- A database holding exactly `elf_sections`, with no other catalog objects. -/
def snapshot {sem : TableSemantics SqlValue Affinity Expr} (t : Table sem) :
    Snapshot ValueModel.sqlValue sem :=
  ⟨fun name => if name = tableName then some ⟨schema, t⟩ else none, {}⟩

/-- What the bridge says about a file. -/
inductive Outcome (sem : TableSemantics SqlValue Affinity Expr) where
  /-- The ELF parse rejects the bytes. -/
  | invalid
  /-- The file parses, but its `elf_sections` rows are outside the modeled profile. -/
  | unsupported
  /-- The rows exist but some value has no SQLite `INTEGER`. -/
  | overflow (reason : Overflow)
  /-- The checked table, possibly with zero rows. -/
  | table (t : Table sem)

/-- `elf_sections` of the file `F` at `path`, as a checked SQLite table. -/
def ofBlob (sem : TableSemantics SqlValue Affinity Expr) (path : String) (F : Blob) : Outcome sem :=
  match Sections.ofBlob path F with
  | .invalid => .invalid
  | .unsupported => .unsupported
  | .rows t =>
    match ofTable sem t with
    | .error e => .overflow e
    | .ok table => .table table

/-- The database of an outcome. Only a `table` has one. -/
def Outcome.snapshot? {sem : TableSemantics SqlValue Affinity Expr} :
    Outcome sem → Option (Snapshot ValueModel.sqlValue sem)
  | .table t => some (snapshot t)
  | _ => none

/-- A fresh D3 connection over a snapshot. The in-memory profile has no backing or cache. -/
def connection {sem : TableSemantics SqlValue Affinity Expr}
    (s : Snapshot ValueModel.sqlValue sem) :
    Connection (CatalogExecutor.profile sem) :=
  ⟨s, (), (), [], {}⟩

/-- The D3 invocation of `SELECT <column> FROM elf_sections WHERE rowid = ?1` with `?1` bound to
`rowid`, as a normalized statement. -/
def pointRead (column : String) (rowid : Int64) : Invocation CatalogExecutor.Names :=
  ⟨⟨⟨tableName, column⟩⟩, some (1, rowid)⟩

end Silmaril.Elf.Sqlelf.SectionsSql
