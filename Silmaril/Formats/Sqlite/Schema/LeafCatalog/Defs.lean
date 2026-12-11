module

public import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
public import Silmaril.Formats.Sqlite.File.LeafCatalog.Thms
public import Silmaril.Semantics.SQLite.Relational.Schema.Projection.Thms

/-! Resolve a complete packed STRICT catalog. Wire decoding, DDL recognition
and record interpretation belong to File.LeafCatalog. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.LeafCatalog

open Silmaril.SQLite.Relational (StrictType)
open Silmaril.SQLite.Relational.Resolved
open Integrity (SchemaRow)

/-- No expression, SELECT or trigger body is admitted. -/
def language : Language where
  expr := fun _ => Empty
  inputs := Empty.elim
  query := Empty
  arity := Empty.elim
  step := fun _ => Empty

/-- A declaration tied to its exact catalog row and parsed column vector.
The alias check is bidirectional so a flag cannot be silently dropped. -/
structure Binding where
  row : SchemaRow
  cols : List File.LeafCatalog.Column
  alias? : Option (Fin cols.length)
  parsed : File.LeafCatalog.columns? row = some cols
  rendered : File.LeafCatalog.schema? row.name row.rootPage cols = some row
  owner : row.type = "table" ∧ row.tableName = row.name ∧ 1 < row.rootPage
  ordinary : reserved row.name = false
  positive : 0 < cols.length
  names : Function.Injective (fun i : Fin cols.length => nameKey (cols.get i).name)
  flags : ∀ i, (cols.get i).rowidAlias = true ↔ alias? = some i
  integer : ∀ i, alias? = some i → (cols.get i).type = .integer

/-- Check the parser result before projecting it. Requiring the reverse
rendering excludes the codec's special unquoted sample. -/
def bind? (row : SchemaRow) : Option {b : Binding // b.row = row} :=
  match parsed : File.LeafCatalog.columns? row with
  | none => none
  | some cols =>
    let a := (List.finRange cols.length).find? fun i => (cols.get i).rowidAlias
    if h : File.LeafCatalog.schema? row.name row.rootPage cols = some row ∧
        (row.type = "table" ∧ row.tableName = row.name ∧ 1 < row.rootPage) ∧
        reserved row.name = false ∧ 0 < cols.length ∧
        (∀ i j, nameKey (cols.get i).name = nameKey (cols.get j).name → i = j) ∧
        (∀ i, (cols.get i).rowidAlias = true ↔ a = some i) ∧
        (∀ i, a = some i → (cols.get i).type = StrictType.integer) then
      let ⟨rendered, owner, ordinary, positive, names, flags, integer⟩ := h
      some ⟨⟨row, cols, a, parsed, rendered, owner, ordinary, positive, names, flags, integer⟩, rfl⟩
    else none

@[implicit_reducible] def Binding.table (b : Binding) : Table language where
  name := b.row.name
  mode := .strict
  width := b.cols.length
  column i := ⟨(b.cols.get i).name, .strict (b.cols.get i).type, none, (b.cols.get i).notNull⟩
  source _ := .supplied none
  layout := match b.alias? with
    | none => .rowid none
    | some i => .alias i .ordinary

/-- Recover the codec's read descriptor from the resolved column and layout,
within this STRICT table profile. -/
def Binding.readerColumn (b : Binding) (i : Fin b.cols.length) : File.LeafCatalog.Column :=
  let col := b.table.column i
  let .strict ty := col.type
  let isAlias := match b.table.layout.organization with
    | .rowid a => decide (a = some i)
    | .withoutRowid => false
  ⟨col.name, ty, col.notNull, isAlias⟩

def assemble (bs : List Binding) : Silmaril.SQLite.Relational.Resolved.Schema language where
  relations := { tables := bs.map (fun b => (b.table, .ordinary)) }

/-- A complete resolution, including physical roots, original SQL and the
logical tables decoded by the existing reader. -/
structure Admission (source : Bytes) where
  snapshot : File.LeafCatalog.Snapshot
  decoded : File.LeafCatalog.decode source = .ok snapshot
  bindings : List Binding
  covers : bindings.map Binding.row = snapshot.tables.map Prod.fst
  names : (nameKey "sqlite_schema" :: nameKey "sqlite_master" ::
    bindings.map fun b => nameKey b.row.name).Nodup
  roots : (bindings.map fun b => b.row.rootPage).Nodup

def Admission.schema {source : Bytes} (a : Admission source) :=
  assemble a.bindings

inductive Refusal where
  | reader (reason : File.LeafCatalog.Error)
  | declaration (row : SchemaRow)
  | catalog
  deriving Repr

def admit (source : Bytes) : Except Refusal (Admission source) :=
  match decoded : File.LeafCatalog.decode source with
  | .error err => .error (.reader err)
  | .ok snapshot => do
    let rows := snapshot.tables.map Prod.fst
    let bindings ← rows.mapM fun row =>
      match bind? row with
      | none => throw (.declaration row)
      | some b => pure b.val
    if h : bindings.map Binding.row = rows ∧
        (nameKey "sqlite_schema" :: nameKey "sqlite_master" ::
          bindings.map fun b => nameKey b.row.name).Nodup ∧
        (bindings.map fun b => b.row.rootPage).Nodup then
      return ⟨snapshot, decoded, bindings, h.1, h.2.1, h.2.2⟩
    else throw .catalog

/-- Keep the original input regardless of admission. -/
structure Inspection where
  source : Bytes
  result : Except Refusal (Admission source)

def inspect (source : Bytes) : Inspection :=
  ⟨source, admit source⟩

/-- Diagnostic access independent of packed-leaf admission. The existing
cursor preserves raw records (including NULL SQL) and reports late errors.
Opening it does not mean the catalog scan will finish. -/
def Inspection.catalogCursor? (report : Inspection) (limits : BTree.Rowid.Limits := {}) :
    Option (File.TextEncoding × BTree.Rowid.Cursor) := do
  let image ← File.parse? report.source
  let cursor ← (BTree.Rowid.openCursor image 1 limits).toOption
  return (image.header.encoding, cursor)

end Silmaril.Formats.Sqlite.Schema.LeafCatalog
