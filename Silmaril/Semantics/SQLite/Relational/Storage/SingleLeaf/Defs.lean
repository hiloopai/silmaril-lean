module

public import Silmaril.Formats.Sqlite.Integrity.Tree.Defs
public import Silmaril.Semantics.SQLite.Relational.Catalog.Thms
public import Silmaril.Semantics.SQLite.Relational.Schema.SqlValue

/-!
# Ordinary single-leaf rowid tables as a physical-to-relational bridge

This file names the current storage fragment used by small SQLite examples:
one ordinary rowid table root whose b-tree is a single table-leaf page, whose
payloads are local and whose records decode to the repository SQLite storage
value model.  The relation is intentionally table-local.  Database composition
below quantifies over named table components so one table can be narrowed to
this fragment without changing the neighbouring table relations.

The bridge is a representation boundary, not a native/runtime equivalence
claim.  Unsupported records, invalid physical pages and bounded-resource
failures remain separate outcomes for callers that expose an executable gate.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Storage.SingleLeaf

open Silmaril.Formats (Bytes)
open Silmaril.SQLite.Relational

variable {Expr : Type}

/-- A boundary result for executable admission layers.  The logical relations in
this file use only the admitted fiber; callers should keep unsupported input,
invalid/corrupt input and resource exhaustion distinct. -/
inductive Boundary (α Unsupported Invalid Limit : Type*) where
  | admitted (value : α)
  | unsupported (reason : Unsupported)
  | invalid (reason : Invalid)
  | limit (reason : Limit)
  deriving Repr

/-- Convert decoded on-disk values into the relational `SqlValue` carrier.  REAL
NaNs are outside this representation boundary; callers may model SQLite's
runtime NaN-to-NULL behavior separately. -/
def sqlValue? : Silmaril.Formats.Sqlite.Value → Option SqlValue
  | .null => some .null
  | .integer value => some (.integer value)
  | .real bits => (Real.ofBits bits).map SqlValue.real
  | .text value => some (.text (Text.utf8 value))
  | .blob value => some (.blob value.data)

namespace Cell

/-- Storage support for a decoded cell: every record field decoded and no stored
REAL NaN remains for this boundary. -/
def Supported (cell : Silmaril.Formats.Sqlite.Integrity.Cell) : Prop :=
  cell.Decoded ∧ ∀ value ∈ cell.record, Silmaril.Formats.Sqlite.Integrity.Value.isNaN value = false

instance (cell : Silmaril.Formats.Sqlite.Integrity.Cell) : Decidable (Supported cell) := by
  unfold Supported
  infer_instance

/-- Decode one cell to a rowid plus relational storage values. -/
def values? (cell : Silmaril.Formats.Sqlite.Integrity.Cell) : Option (Int64 × List SqlValue) := do
  let rowid ← cell.rowid
  let values ← cell.record.mapM sqlValue?
  pure (rowid, values)

end Cell

/-- The schema facts needed to interpret rowid-table payloads.  The physical
root is metadata for admission only; logical observations below deliberately do
not include it, so root-page remaps (for example during VACUUM) are not visible
at this boundary. -/
structure TableMetadata (schema : TableSchema Affinity Expr) where
  name : String
  rootPage : Nat
  sql : String := ""
  rowidAlias : Option schema.Index := none
  ordinaryRowid : schema.organization = .rowid rowidAlias

namespace TableMetadata

variable {schema : TableSchema Affinity Expr} (metadata : TableMetadata schema)

/-- Apply SQLite's INTEGER PRIMARY KEY alias convention at the observation
boundary.  The on-disk record slot is not trusted here to have any particular
value; support for stricter catalog languages can add that as a separate table
relation. -/
def applyRowidAlias (rowid : Int64) (values : List SqlValue) : List SqlValue :=
  match metadata.rowidAlias with
  | none => values
  | some index => values.set index.val (.integer rowid)

end TableMetadata

/-- Logical row observation for a checked relational row: optional rowid plus
cells in declared-column order. -/
def tableRowObservation {schema : TableSchema Affinity Expr}
    (row : TableRow ValueModel.sqlValue schema) : Option Int64 × List SqlValue :=
  (row.rowId?, List.ofFn row.get)

/-- Decode physical cells to the row observations used for comparison with a
checked relational table. -/
def decodedRows? {schema : TableSchema Affinity Expr} (metadata : TableMetadata schema)
    (cells : List Silmaril.Formats.Sqlite.Integrity.Cell) : Option (List (Option Int64 × List SqlValue)) :=
  cells.mapM fun cell => do
    let (rowid, values) ← Cell.values? cell
    pure (some rowid, metadata.applyRowidAlias rowid values)

/-- The table-local observation exported by this bridge.  It intentionally omits
physical root pages and neighbouring schema objects. -/
structure TableObservation (schema : TableSchema Affinity Expr) where
  name : String
  rows : List (Option Int64 × List SqlValue)

/-- The physical premises for the ordinary single-leaf rowid fragment.  These are
spelled out rather than hidden behind an executable cursor: page scope, root kind,
leaf geometry, local payloads, rowid order/uniqueness and record support are
independent assumptions at this boundary. -/
structure PagePremises (file : Bytes) (header : Silmaril.Formats.Sqlite.Integrity.Header) (root : Nat)
    (leaf : Silmaril.Formats.Sqlite.Integrity.Leaf) : Prop where
  scope : Silmaril.Formats.Sqlite.Integrity.Tree.Scope file header
  pageAt : Silmaril.Formats.Sqlite.Integrity.Tree.PageAt file header root (.leaf leaf)
  rootRange : 1 ≤ root ∧ root ≤ header.pageCount
  rootKind : leaf.kind = Silmaril.Formats.Sqlite.Integrity.LeafKind.table
  layout : leaf.Layout header.usableSize root
  noFreeblock : leaf.firstFreeblock = 0
  localPayload : ∀ cell ∈ leaf.cells, cell.payloadLength ≤ Silmaril.Formats.Sqlite.Integrity.LeafKind.table.maxLocal header.usableSize
  ordered : (Silmaril.Formats.Sqlite.Integrity.Tree.BTree.leaf root leaf).Ordered
  rowidsSortedUnique : ((leaf.cells.filterMap Silmaril.Formats.Sqlite.Integrity.Cell.rowid).map Int64.toInt).Pairwise (· < ·)
  decoded : ∀ cell ∈ leaf.cells, cell.Decoded
  storageSupported : ∀ cell ∈ leaf.cells, ∀ value ∈ cell.record, Silmaril.Formats.Sqlite.Integrity.Value.isNaN value = false

namespace PagePremises

variable {file : Bytes} {header : Silmaril.Formats.Sqlite.Integrity.Header} {root : Nat} {leaf : Silmaril.Formats.Sqlite.Integrity.Leaf}

/-- The explicit page premises imply the per-page validity predicate used by the
validated rowid-tree statement. -/
theorem valid (h : PagePremises file header root leaf) :
    Silmaril.Formats.Sqlite.Integrity.Tree.TablePage.Valid header root (.leaf leaf) :=
  ⟨h.layout, h.noFreeblock, h.localPayload⟩

/-- Support for every row cell on the page. -/
theorem cellSupported (h : PagePremises file header root leaf) :
    ∀ cell ∈ leaf.cells, Cell.Supported cell :=
  fun cell mem => ⟨h.decoded cell mem, h.storageSupported cell mem⟩

end PagePremises

/-- General rowid-tree interpretation of one named relational table.  This is
larger than the single-leaf fragment: the tree may have interior pages, but the
logical table observation is still table-local and root-remap independent. -/
structure RowidTreeTable (sem : TableSemantics SqlValue Affinity Expr)
    (file : Bytes) (header : Silmaril.Formats.Sqlite.Integrity.Header) {schema : TableSchema Affinity Expr}
    (metadata : TableMetadata schema) (table : CheckedTable ValueModel.sqlValue sem schema)
    (tree : Silmaril.Formats.Sqlite.Integrity.Tree.BTree) : Prop where
  physical : Silmaril.Formats.Sqlite.Integrity.Tree.TableTree file header metadata.rootPage tree
  supported : ∀ cell ∈ tree.rows, Cell.Supported cell
  rows : decodedRows? metadata tree.rows = some (table.rows.map tableRowObservation)

/-- Some rowid tree interprets the named relational table. -/
def SomeRowidTreeTable (sem : TableSemantics SqlValue Affinity Expr)
    (file : Bytes) (header : Silmaril.Formats.Sqlite.Integrity.Header) {schema : TableSchema Affinity Expr}
    (metadata : TableMetadata schema) (table : CheckedTable ValueModel.sqlValue sem schema) : Prop :=
  ∃ tree, RowidTreeTable sem file header metadata table tree

namespace RowidTreeTable

variable {sem : TableSemantics SqlValue Affinity Expr}
variable {file : Bytes} {header : Silmaril.Formats.Sqlite.Integrity.Header} {schema : TableSchema Affinity Expr}
variable {metadata : TableMetadata schema} {table : CheckedTable ValueModel.sqlValue sem schema}

/-- The logical observation of a related table, without the physical root page. -/
def observation {tree : Silmaril.Formats.Sqlite.Integrity.Tree.BTree}
    (_h : RowidTreeTable sem file header metadata table tree) : TableObservation schema :=
  ⟨metadata.name, table.rows.map tableRowObservation⟩

end RowidTreeTable

/-- The ordinary single-leaf specialization of `RowidTreeTable`. -/
structure SingleLeafTable (sem : TableSemantics SqlValue Affinity Expr)
    (file : Bytes) (header : Silmaril.Formats.Sqlite.Integrity.Header) {schema : TableSchema Affinity Expr}
    (metadata : TableMetadata schema) (leaf : Silmaril.Formats.Sqlite.Integrity.Leaf)
    (table : CheckedTable ValueModel.sqlValue sem schema) where
  page : PagePremises file header metadata.rootPage leaf
  rows : decodedRows? metadata leaf.cells = some (table.rows.map tableRowObservation)

namespace SingleLeafTable

variable {sem : TableSemantics SqlValue Affinity Expr}
variable {file : Bytes} {header : Silmaril.Formats.Sqlite.Integrity.Header} {schema : TableSchema Affinity Expr}
variable {metadata : TableMetadata schema} {leaf : Silmaril.Formats.Sqlite.Integrity.Leaf}
variable {table : CheckedTable ValueModel.sqlValue sem schema}

/-- The logical observation of a single-leaf table, without the physical root
page. -/
def observation (_h : SingleLeafTable sem file header metadata leaf table) :
    TableObservation schema :=
  ⟨metadata.name, table.rows.map tableRowObservation⟩

end SingleLeafTable

/-! ## Table-local composition -/

/-- A named table relation over a shared physical carrier.  This concrete alias
is intentionally small; the generic dependent database-composition work can
replace it without changing the storage bridge above. -/
abbrev TableRel (Physical : Type*) (sem : TableSemantics SqlValue Affinity Expr) :=
  String → Physical → (schema : TableSchema Affinity Expr) →
    CheckedTable ValueModel.sqlValue sem schema → Prop

/-- A database satisfies a family of table-local relations when every present
checked table satisfies its own named component.  There is no dependency on
neighbouring tables in this predicate. -/
def DatabaseTablesRel {Physical : Type*} {sem : TableSemantics SqlValue Affinity Expr}
    (rel : TableRel Physical sem) (physical : Physical)
    (db : PackedDatabase ValueModel.sqlValue sem) : Prop :=
  ∀ name schema table, db name = some ⟨schema, table⟩ → rel name physical schema table

/-- Replace the relation for one table name, leaving all neighbours untouched. -/
def specializeTable {Physical : Type*} {sem : TableSemantics SqlValue Affinity Expr}
    [DecidableEq String] (base : TableRel Physical sem) (target : String)
    (narrow : TableRel Physical sem) : TableRel Physical sem :=
  fun name physical schema table =>
    if name = target then narrow name physical schema table else base name physical schema table

end Silmaril.SQLite.Relational.Storage.SingleLeaf
