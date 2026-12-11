module

public import Silmaril.Machine.SQLite.Relational.Bridge.Defs

/-!
# Admitted in-memory SQLite rows as schema-indexed relational tables

This module is deliberately narrow.  It relates an already admitted in-memory
row-list snapshot to the existing D3 `CheckedTable`/`PackedDatabase`
formalization.  It is **not** a SQLite parser, planner, storage engine, or a
claim about arbitrary SQLite files.

The concrete side records only the observations that the current in-memory
slice needs: a visible table name, declaration-order column labels, row order,
one rowid-bearing row identity per row, and SQLite storage-class cells.
A denotation exists only when every concrete cell is admitted by the D4-to-D3
value bridge and the target generic table is already checked by D3.  Unsupported
states therefore fail to denote rather than being repaired here: mismatched row
widths, NaN REAL values, missing cells for a requested column, invalid D3
constraints, WITHOUT ROWID tables, and broader SQL/transaction/file behavior are
outside this relation.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.InMemory.Relational

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.CatalogExecutor (Target)

/-- Location of an admitted in-memory table when it is also supplied to the
existing VM-shaped memory catalog.  The denotation below does not allocate or
interpret addresses; callers provide them. -/
structure Address where
  database : Nat
  root : Nat
  deriving DecidableEq, Repr

/-- One admitted concrete row.  Rows are ordered by the surrounding table list.
The rowid is an observed identity for ordinary rowid tables, not a derived
ordinal.  Equal `cells` lists may occur at several rowids. -/
structure Row where
  rowid : Int64
  cells : List Silmaril.Formats.Sqlite.Value
  deriving DecidableEq

namespace Row

/-- Concrete rowid equality used by supported point reads. -/
def matchesKey (row : Row) (key : Int64) : Bool := row.rowid == key

end Row

/-- An admitted concrete table.  `columns` are declaration-order result labels;
`rows` preserve the concrete order and duplicate tuples. -/
structure Table where
  columns : List String
  rows : List Row
  deriving DecidableEq

/-- Faults of the detached in-memory observation function.  A value fault is the
D4-to-D3 bridge rejecting a storage value (currently NaN REAL); `rowShape` means
that the concrete row does not contain the requested schema column. -/
inductive ReadFault where
  | value (error : Bridge.ReadFailure)
  | rowShape
  deriving DecidableEq

namespace Row

/-- Read one concrete cell without SQLite's VM default-NULL repair.  Admitted
rows must have the schema width, so a missing cell is a fault. -/
def readCell (row : Row) (column : Nat) : Except ReadFault SqlValue :=
  match row.cells[column]? with
  | none => .error .rowShape
  | some cell => (Bridge.transferCell cell).mapError .value

end Row

/-- First-match point read over the concrete row order.  Absence of a rowid is a
successful `none`; a present SQL NULL is `some .null`. -/
def readCellRows : List Row → Nat → Int64 → Except ReadFault (Option SqlValue)
  | [], _, _ => .ok none
  | row :: rest, column, key =>
      if row.matchesKey key then (row.readCell column).map some else readCellRows rest column key

namespace Table

/-- Supported in-memory point read by rowid and zero-based schema column. -/
def readCell (table : Table) (column : Nat) (key : Int64) :
    Except ReadFault (Option SqlValue) :=
  readCellRows table.rows column key

end Table

variable {Expr : Type} {sem : TableSemantics SqlValue Affinity Expr}

/-- Observation relation for one row.  It preserves row identity, schema width,
column order and admitted storage values.  It is intentionally rowid-table only:
WITHOUT ROWID schemas have `row.rowId? = none` and cannot satisfy the first
field. -/
structure RowObserves (schema : TableSchema Affinity Expr) (raw : Row)
    (row : TableRow ValueModel.sqlValue schema) : Prop where
  rowid : row.rowId? = some raw.rowid
  width : raw.cells.length = schema.width
  cell : ∀ i : schema.Index,
    ∃ concrete, raw.cells[i.val]? = some concrete ∧
      Bridge.transferCell concrete = .ok (row.get i)

/-- Observation relation for one table.  It preserves declaration-order column
labels and ordered rows.  Duplicate tuples are preserved by `List.Forall₂`; D3
constraints decide which rowid/key duplicates are admissible. -/
def TableObserves (schema : TableSchema Affinity Expr) (raw : Table)
    (table : CheckedTable ValueModel.sqlValue sem schema) : Prop :=
  raw.columns = List.ofFn schema.name ∧
    List.Forall₂ (RowObserves schema) raw.rows table.rows

/-- A visible in-memory catalog entry: physical address, concrete observation
and its checked generic table share one schema index. -/
abbrev CatalogEntry (sem : TableSemantics SqlValue Affinity Expr) :=
  Σ schema : TableSchema Affinity Expr,
    Address × Table × CheckedTable ValueModel.sqlValue sem schema

/-- The admitted concrete catalog names visible checked generic tables.  Missing
names must be missing generically.  Extra VM roots are not claimed; callers that
need address uniqueness can add it as a separate invariant. -/
def DatabaseObserves (catalog : String → Option (CatalogEntry sem))
    (memory : Silmaril.Formats.Sqlite.Vdbe.Database)
    (db : PackedDatabase ValueModel.sqlValue sem) : Prop :=
  ∀ name, match catalog name with
    | none => db name = none
    | some ⟨schema, address, raw, table⟩ =>
        (∃ vmTable, memory address.database address.root = some vmTable ∧
          vmTable.entries = raw.rows.map fun row => (row.rowid.toInt, row.cells)) ∧
        db name = some ⟨schema, table⟩ ∧ TableObserves schema raw table

end Silmaril.Machine.SQLite.InMemory.Relational
