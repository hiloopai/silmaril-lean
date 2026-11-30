module

public import Silmaril.Semantics.SQLite.Relational.Table.Defs
public import Silmaril.Semantics.SQLite.Relational.Schema.SqlValue
public import Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Defs

/-! Ordered projections of checked SQLite tables to annotated Parquet. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection

open Silmaril.SQLite.Relational Silmaril.Relational
open Silmaril.Formats.Parquet

variable {Expr : Type}

/-- Resolved positions of the two selected leaves. The caller supplies their
output order and the existing checked table supplies the input row order. -/
structure Selection (schema : TableSchema Affinity Expr) where
  integer : schema.Index
  text : schema.Index
  textFirst : Bool
  distinct : integer ≠ text

inductive ResolveError where
  | missingColumn (name : String)
  | sameColumn (name : String)
  deriving DecidableEq, Repr

/-- Resolve names using the table's normalized identifier spelling. -/
def resolve (schema : TableSchema Affinity Expr) (integer text : String) (textFirst : Bool) :
    Except ResolveError (Selection schema) := do
  let some intColumn := schema.findColumn integer | .error (.missingColumn integer)
  let some textColumn := schema.findColumn text | .error (.missingColumn text)
  if distinct : intColumn ≠ textColumn then .ok ⟨intColumn, textColumn, textFirst, distinct⟩
  else .error (.sameColumn text)

/-- The three non-null requirements enforced by the checked table's row policy.
An ordinary nullable ROWID primary key remains nullable unless it is an alias. -/
def required (schema : TableSchema Affinity Expr) (i : schema.Index) : Bool :=
  (schema.column i).notNull ||
    (schema.requiresPrimaryKeyNotNull && schema.primaryKey.any (fun key => key.columns.contains i)) ||
    (match schema.organization with
    | .rowid aliasColumn => aliasColumn == some i
    | .withoutRowid => false)

variable {schema : TableSchema Affinity Expr} {sem : TableSemantics SqlValue Affinity Expr}

def Selection.descriptor (selection : Selection schema) : Utf8.Descriptor :=
  ⟨selection.textFirst, (schema.name selection.integer, !required schema selection.integer),
    (schema.name selection.text, !required schema selection.text)⟩

def scanSchema (schema : TableSchema Affinity Expr) : Scan.Schema String Unit :=
  ⟨schema.width, fun i => (schema.name i, ())⟩

def Selection.projection (selection : Selection schema) : Scan.Projection (scanSchema schema) :=
  let columns := selection.descriptor.arrange selection.integer selection.text
  ⟨2, Fin.cases columns.1 (fun _ => columns.2)⟩

def scanRow (row : TableRow ValueModel.sqlValue schema) : Scan.Row (scanSchema schema) (fun _ => SqlValue) :=
  fun i => match row.get i with
    | .null => none
    | value => some value

/-- Project the existing checked row list. Recover SQL NULL from the scan's
absent slot, leaving every present SQLite storage value intact. -/
def observe (selection : Selection schema) (table : CheckedTable ValueModel.sqlValue sem schema) :
    List (List SqlValue) :=
  (selection.projection.project (table.rows.map scanRow)).map fun row =>
    [(row (0 : Fin 2)).getD .null, (row (1 : Fin 2)).getD .null]

/-- Apply the landed bounded Int32/UTF-8 TEXT writer to the ordered observation.
Use the table row count to check the source cap before allocating projected rows. -/
def encode (limits : FlatProjection.Events.Limits) (selection : Selection schema)
    (table : CheckedTable ValueModel.sqlValue sem schema) : Except Parquet.WriteError Silmaril.Formats.Bytes :=
  if table.rows.length > limits.primitive.maxFileRows then
    .error (.rowLimit limits.primitive.maxFileRows table.rows.length)
  else Parquet.encode limits selection.descriptor (observe selection table)

end Silmaril.Formats.Sqlite.ResultInterop.Utf8.Parquet.Projection
