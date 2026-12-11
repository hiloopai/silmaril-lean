module

public import SqliteCreate.Session.Database
public import Silmaril.Machine.SQLite.InMemory.Relational.Thms
public import Silmaril.Semantics.Relational.Scan.Defs

/-!
# Concrete session tables as in-memory relational denotations

This tool-side module is the dependency boundary from the executable
`SqliteCreate.Session` helper into the library model.  The direction is one-way:
the executable session imports the library's detached in-memory D3 denotation;
no `Silmaril.Machine` module imports this tool library.

The adapter below is deliberately relational.  A concrete session table and its
`Store` rows may denote any caller-supplied D3 checked table whose schema and
ordered rows match through `InMemory.Relational.TableObserves`.  This avoids
claiming that the shell parser or session code has implemented all D3 admission
rules.

## D3 point target versus `Relational.Scan`

The existing detached theorem targets `CatalogExecutor.Target` because the
supported D3 executor is a rowid point-read interface: a target fixes one
checked SQLite table and one schema column, and `Target.lookup`/`Matches` encode
success, miss, SQL NULL and rowid identity.  That is the right target for the
current concrete shell observation, which supports `WHERE rowid = k` / INTEGER
PRIMARY KEY point reads.

`Silmaril.Relational.Scan` is a more generic ordered nullable-table scan and
projection model.  It is the right reuse point for future full table scans,
projection reordering and select/filter composition.  The conversion seam is
`TableRepresents`: it exposes declaration-order labels and ordered concrete
rows before D3 point lookup.  A later module can map that ordered table into a
`Scan.Observation` (choosing how SQLite NULL becomes `none`) and then prove scan
projection/filter laws there.  This PR does not assert that D3 targets and Scan
observations are the same generic target.
-/

public section

namespace SqliteSession.RelationalDenotation

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.CatalogExecutor (Target)
open Silmaril.Machine.SQLite.VirtualMachine.Writable (TableId Rows Row Store)

abbrev IRow := Silmaril.Machine.SQLite.InMemory.Relational.Row
abbrev ITable := Silmaril.Machine.SQLite.InMemory.Relational.Table

variable {Expr : Type} {sem : TableSemantics SqlValue Affinity Expr}

/-- Case-insensitive name match used by the concrete session catalog. -/
def sameName (a b : String) : Bool := a.toLower == b.toLower

/-- Public version of the session's table lookup, for representation theorems. -/
def table? (db : Database) (name : String) : Option Table :=
  db.tables.find? (fun t => sameName t.name name)

def tableId? (db : Database) (table : Table) : Option TableId :=
  if db.tables.any (fun t => t.root == table.root) then some ⟨⟨0⟩, ⟨table.root⟩⟩ else none

/-- A store entry denotes one detached in-memory row when its concrete rowid is
represented exactly by the detached row's `Int64` identity and its cells are
identical.  Out-of-range arbitrary stores therefore do not denote. -/
def EntryRepresents (entry : Int × Row) (raw : IRow) : Prop :=
  raw.rowid.toInt = entry.1 ∧ raw.cells = entry.2

/-- Preserve row order and duplicate tuples from the concrete session store. -/
def RowsRepresent (rows : Rows) (rawRows : List IRow) : Prop :=
  List.Forall₂ EntryRepresents rows rawRows

/-- Concrete session table metadata plus its store rows expose one detached
in-memory table: table identity is external, labels are declaration-order
column names, rows remain in store order, and duplicate cell lists are allowed. -/
def TableRepresents (table : Table) (rows : Rows) (raw : ITable) : Prop :=
  raw.columns = table.columns.map Column.name ∧ RowsRepresent rows raw.rows

/-- A concrete session table denotes a checked D3 table through the existing
detached relation. -/
def TableDenotes (table : Table) (rows : Rows) (schema : TableSchema Affinity Expr)
    (checked : CheckedTable ValueModel.sqlValue sem schema) : Prop :=
  ∃ raw, TableRepresents table rows raw ∧
    Silmaril.Machine.SQLite.InMemory.Relational.TableObserves schema raw checked

/-- A concrete session database denotes a named checked table when the session
catalog resolves the table, the store contains its rows, and those rows denote
the supplied D3 checked table. -/
def DatabaseDenotesTable (db : Database) (name : String) (schema : TableSchema Affinity Expr)
    (checked : CheckedTable ValueModel.sqlValue sem schema) : Prop :=
  ∃ table id rows,
    table? db name = some table ∧ tableId? db table = some id ∧ db.store id = some rows ∧
      TableDenotes table rows schema checked

/-- Any represented concrete table inherits the detached D3 point-read theorem. -/
theorem table_readCell_eq_lookup {table : Table} {rows : Rows}
    {schema : TableSchema Affinity Expr} {checked : CheckedTable ValueModel.sqlValue sem schema}
    (h : TableDenotes (sem := sem) table rows schema checked) (column : schema.Index)
    (key : Int64) :
    ∃ raw, TableRepresents table rows raw ∧
      raw.readCell column.val key =
        Except.ok ((⟨schema, column, checked⟩ : Target sem).lookup key) := by
  rcases h with ⟨raw, hraw, hobs⟩
  exact ⟨raw, hraw, hobs.readCell_eq_lookup column key⟩

/-! ## Concrete checked end-to-end shell observation -/

def exampleSemantics : TableSemantics SqlValue Affinity Unit where
  evalGenerated _ _ := none
  evalCheck _ _ := none
  keyEqual _ _ a b := decide (a = b)
  foreignEqual _ _ a b := decide (a = b)

def valueColumn : Column :=
  ⟨"value", none, false, false⟩

def exampleSchema : TableSchema Affinity Unit where
  mode := .dynamic
  width := 1
  column _ := ⟨"value", .dynamicAny, none, false⟩
  uniqueNames := fun {_ _} _ => Subsingleton.elim _ _
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial

def exampleIndex : exampleSchema.Index := ⟨0, by decide⟩

def genericRow (id value : Int64) :
    TableRow ValueModel.sqlValue exampleSchema :=
  TableRow.ofCells id (fun _ => ⟨.integer value, rfl⟩)

def exampleChecked : CheckedTable ValueModel.sqlValue exampleSemantics exampleSchema :=
  ⟨[genericRow 1 7], by decide⟩

def createStmt : Statement :=
  .create "items" [valueColumn] false

def insertStmt : Statement :=
  .insert "items" none [[.integer 7]]

def selectStmt : Statement :=
  .select "items" none (some ⟨"rowid", 1⟩) none

def exampleTableId : TableId := ⟨⟨0⟩, ⟨2⟩⟩

def emptyStore : Store := fun _ => none

def afterCreate : Database where
  tables := [⟨"items", 2, [valueColumn], false⟩]
  nextRoot := 3
  store := Store.set emptyStore exampleTableId []

def afterInsert : Database where
  tables := [⟨"items", 2, [valueColumn], false⟩]
  nextRoot := 3
  store := Store.set emptyStore exampleTableId [(1, [.integer 7])]

private theorem rowObserves :
    Silmaril.Machine.SQLite.InMemory.Relational.RowObserves exampleSchema ⟨1, [.integer 7]⟩ (genericRow 1 7) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i
  have hi : i = exampleIndex := by
    apply Fin.ext
    simp [exampleIndex]
    have bound : i.val < 1 := by simpa [exampleSchema] using i.isLt
    omega
  subst i
  exact ⟨.integer 7, rfl, rfl⟩

private theorem exampleTableDenotes :
    TableDenotes (sem := exampleSemantics)
      ⟨"items", 2, [valueColumn], false⟩ [(1, [.integer 7])] exampleSchema exampleChecked := by
  refine ⟨⟨["value"], [⟨1, [.integer 7]⟩]⟩, ?_, ?_⟩
  · exact ⟨rfl, List.Forall₂.cons ⟨rfl, rfl⟩ List.Forall₂.nil⟩
  · exact ⟨rfl, List.Forall₂.cons rowObserves List.Forall₂.nil⟩

/-- The concrete session database reached by the supported path `CREATE TABLE`;
`INSERT` denotes the D3 checked table used by the detached point-read theorem.
`RelationalDenotation.Checks` evaluates the actual `SELECT ... WHERE rowid = 1`
observation against this database. -/
theorem concrete_session_select_denotes :
    DatabaseDenotesTable (sem := exampleSemantics) afterInsert "items" exampleSchema exampleChecked ∧
    ∃ raw, TableRepresents ⟨"items", 2, [valueColumn], false⟩ [(1, [.integer 7])] raw ∧
      raw.readCell exampleIndex.val 1 =
        Except.ok ((⟨exampleSchema, exampleIndex, exampleChecked⟩ :
          Target exampleSemantics).lookup 1) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨"items", 2, [valueColumn], false⟩, ⟨⟨0⟩, ⟨2⟩⟩, [(1, [.integer 7])],
      by simp [table?, afterInsert, sameName], by simp [tableId?, afterInsert], rfl,
      exampleTableDenotes⟩
  · exact table_readCell_eq_lookup exampleTableDenotes exampleIndex 1

end SqliteSession.RelationalDenotation
