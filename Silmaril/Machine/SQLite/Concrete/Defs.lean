module

public import Silmaril.Machine.SQLite.VirtualMachine.Writable.Defs

/-! # Concrete state models for SQLite observations

Three genuinely distinct types model the table, database and database-collection
levels of SQLite state.

* `TableState` wraps a sorted rowid-entry list with an ascending invariant.
* `DatabaseState` maps `TableKey`s to optional `TableState`s.
* `DbCollectionState` maps `DbId`s to optional `DatabaseState`s.

None is a type alias of another.

**Morphisms.** `flatten` projects the layered collection to the flat `Store`
consumed by the writable VDBE executor.  Singleton lifts embed one table into
a database, one database into a collection, or one table in one database into
a collection.

**Single-DB setting.** `SingleDbConfig` captures the common case of one
database identity carrying all tables.  The VFS file is *not* part of the
logical state; it is a backing concern referenced by the existing
`Relational.Bridge.Connection`.  Multi-DB logical state does not assert a
`TableId → VFS name` mapping.

**Observations.** `ReadObs` and `WriteObs` record the result of a point
lookup and the before/after state of a committed write, using the existing
writable VDBE executor. -/

@[expose] public section

namespace Silmaril.Machine.SQLite.Concrete

open Silmaril.Machine.SQLite.VirtualMachine.Writable
open Silmaril.Formats.Sqlite (Value)

-- ============================================================
-- § 1. Table state
-- ============================================================

/-- Ascending-rowid check on a row list; decidable for concrete lists. -/
def rowsAscending : Rows → Bool
  | [] => true
  | [_] => true
  | (k₁, _) :: (k₂, v₂) :: rest =>
      decide (k₁ < k₂) && rowsAscending ((k₂, v₂) :: rest)

/-- A table's logical state: an ordered list of `(rowid, row)` pairs with an
ascending-rowid invariant.  This is a structure, genuinely distinct from the
bare `Rows` list alias and from the two partial-map types below. -/
structure TableState where
  entries : Rows
  sorted : rowsAscending entries = true

namespace TableState

protected def mk' (entries : Rows) (h : rowsAscending entries = true := by decide) :
    TableState := ⟨entries, h⟩

def empty : TableState := ⟨[], rfl⟩

def lookup (ts : TableState) (key : Int) : Option Row :=
  ts.entries.lookup key

def toRows : TableState → Rows := TableState.entries

/-- Two table states are equal iff their entries are equal (proof irrelevance). -/
instance : DecidableEq TableState := fun a b =>
  match decEq a.entries b.entries with
  | .isTrue h => .isTrue (by cases a; cases b; cases h; rfl)
  | .isFalse h => .isFalse (fun h' => h (congrArg TableState.entries h'))

end TableState

-- ============================================================
-- § 2. Database state
-- ============================================================

/-- A single database's logical state: a partial map from stable table keys to
table states.  A `none` value means the table does not exist in this database.
This is a function type whose domain (`TableKey`) and codomain
(`Option TableState`) distinguish it from `TableState` and from
`DbCollectionState`. -/
def DatabaseState := TableKey → Option TableState

namespace DatabaseState

instance : Inhabited DatabaseState := ⟨fun _ => none⟩

def empty : DatabaseState := fun _ => none

def get (ds : DatabaseState) (key : TableKey) : Option TableState := ds key

def set (ds : DatabaseState) (key : TableKey) (ts : TableState) : DatabaseState :=
  fun k => if k = key then some ts else ds k

/-- Lift a single table into a one-table database state. -/
def singleton (key : TableKey) (ts : TableState) : DatabaseState :=
  fun k => if k = key then some ts else none

end DatabaseState

-- ============================================================
-- § 3. DB-collection state
-- ============================================================

/-- Multiple databases attached to a connection.  The partial map from database
identities to database states separates multi-DB logical state from VFS naming:
this type does **not** assert a `TableId → VFS-file-name` mapping. -/
def DbCollectionState := DbId → Option DatabaseState

namespace DbCollectionState

instance : Inhabited DbCollectionState := ⟨fun _ => none⟩

def empty : DbCollectionState := fun _ => none

def get (cs : DbCollectionState) (db : DbId) : Option DatabaseState := cs db

def set (cs : DbCollectionState) (db : DbId) (ds : DatabaseState) : DbCollectionState :=
  fun d => if d = db then some ds else cs d

/-- Lift a single database state into a one-database collection. -/
def singleton (db : DbId) (ds : DatabaseState) : DbCollectionState :=
  fun d => if d = db then some ds else none

end DbCollectionState

-- ============================================================
-- § 4. Flatten: layered → flat Store
-- ============================================================

/-- Project the layered collection to the flat `Store` consumed by the writable
VDBE executor.  Each `TableId` resolves through its `DbId` then its
`TableKey`. -/
def flatten (cs : DbCollectionState) : Store :=
  fun table =>
    match cs table.db with
    | none => none
    | some dbState =>
      match dbState table.key with
      | none => none
      | some tableState => some tableState.entries

-- ============================================================
-- § 5. Composed singleton lift
-- ============================================================

/-- Lift one table in one database to a collection. -/
def singleTable (db : DbId) (key : TableKey) (ts : TableState) : DbCollectionState :=
  DbCollectionState.singleton db (DatabaseState.singleton key ts)

-- ============================================================
-- § 6. Single-DB setting
-- ============================================================

/-- In the single-database setting one database identity carries all tables.
The VFS file is not part of the logical state; it is a backing concern
referenced by the existing `Relational.Bridge.Connection`.  Multi-DB logical
state does not imply a `TableId → VFS name` mapping. -/
structure SingleDbConfig where
  db : DbId
  tables : DatabaseState

namespace SingleDbConfig

def toCollection (cfg : SingleDbConfig) : DbCollectionState :=
  DbCollectionState.singleton cfg.db cfg.tables

def toStore (cfg : SingleDbConfig) : Store :=
  flatten cfg.toCollection

end SingleDbConfig

-- ============================================================
-- § 7. Observations
-- ============================================================

/-- A read observation: the result of a point lookup at a table and rowid key
in the flat store.  Uses the writable VM's `Rows.lookup`. -/
structure ReadObs where
  table : TableId
  key : Int
  result : Option Row
  deriving DecidableEq

/-- Observe a read on the flat store. -/
def observeRead (store : Store) (table : TableId) (key : Int) : ReadObs :=
  ⟨table, key, (store table).bind (Rows.lookup key ·)⟩

/-- A write observation: the committed-store state of a table before and after
a writable VM run. -/
structure WriteObs where
  table : TableId
  before : Option Rows
  after : Option Rows
  deriving DecidableEq

/-- Observe the write effect on a specific table after a writable VM run,
using the existing executable. -/
def observeWrite (store : Store) (outcome : Outcome) (table : TableId) : WriteObs :=
  ⟨table, store table, outcome.config.committed table⟩

end Silmaril.Machine.SQLite.Concrete
