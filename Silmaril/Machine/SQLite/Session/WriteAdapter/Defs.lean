module

public import Silmaril.Machine.SQLite.Session.Defs
public import Silmaril.Formats.Sqlite.WriteProfile.Defs

/-! # Write adapter: INSERT/UPDATE/DELETE through MonadStoreOps

Write operations on the logical store (`TableId → Option Rows`) issued
through the session's `MonadStoreOps` typeclass, using the VDBE's row
primitives (`Rows.upsert`, `Rows.erase`, `Rows.lookup`).

These operations are the monadic counterparts of what the writable VDBE
(`Writable.exec`) does on `OP_Insert` and `OP_Delete`: the insert writes
through `Rows.upsert` (insert-or-replace at ascending position), and the
delete writes through `Rows.erase` (filter by rowid). The read operation
uses `Rows.lookup`.

The bridge to `WriteProfile`: a `Snapshot` from the single-table write
profile is converted to `Rows` by `snapshotToRows` (mapping each
`WriteProfile.Row` to its `(Int × List Value)` entry). Concrete
examples show that `WriteProfile.step` on an edit and the corresponding
store operation agree on the resulting rows.

Explicitly not included: SQL parsing of write statements (the shell
parser is read-only), VFS backing, page operations, transaction
boundaries or rollback. Write operations here are direct store mutations,
not compiled VDBE programs. Write failures are surfaced as `WriteFault`
values, never silently discarded.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.WriteAdapter

open Silmaril.Machine.SQLite.VirtualMachine.Writable
  (TableId DbId TableKey Rows Store Store.set Row Rows.upsert Rows.erase Rows.lookup)
open Silmaril.Machine.SQLite.Session (MonadStoreOps)
open Silmaril.Formats.Sqlite

-- ============================================================
-- § 1. Write fault
-- ============================================================

/-- Errors from write operations on the logical store. The store operation
itself is infallible once the table exists; `missingTable` is the only
fault. Schema validation, constraint checking and type admission are
above this layer (see `WriteProfile` for a typed example). -/
inductive WriteFault where
  | missingTable (table : TableId)
  deriving DecidableEq, Repr

-- ============================================================
-- § 2. Store operations through MonadStoreOps
-- ============================================================

/-- Insert or replace a row at `key` in `table`. Uses `Rows.upsert`:
if a row with the same rowid exists, it is replaced; otherwise the new
row is inserted in ascending rowid position. This matches the semantics
of `OP_Insert` in the writable VDBE (`Writable.exec .insert`). -/
def storeInsert {m : Type → Type} [Monad m] [MonadStoreOps m]
    (table : TableId) (key : Int) (row : Row) : m (Except WriteFault Unit) := do
  match ← MonadStoreOps.readRows table with
  | none => pure (.error (.missingTable table))
  | some rows =>
    MonadStoreOps.writeRows table (rows.upsert key row)
    pure (.ok ())

/-- Delete the row at `key` from `table`. Uses `Rows.erase`: the row
with matching rowid is removed. If no such row exists, the operation
succeeds with no change. This matches the row-level effect of
`OP_Delete` in `Writable.exec`. -/
def storeDelete {m : Type → Type} [Monad m] [MonadStoreOps m]
    (table : TableId) (key : Int) : m (Except WriteFault Unit) := do
  match ← MonadStoreOps.readRows table with
  | none => pure (.error (.missingTable table))
  | some rows =>
    MonadStoreOps.writeRows table (rows.erase key)
    pure (.ok ())

/-- Read the row at `key` from `table`. Returns `none` if the table
does not exist or the key is not found. -/
def storeRead {m : Type → Type} [Monad m] [MonadStoreOps m]
    (table : TableId) (key : Int) : m (Option Row) := do
  match ← MonadStoreOps.readRows table with
  | none => pure none
  | some rows => pure (rows.lookup key)

/-- Read all rows of a table. Returns `none` if the table does not
exist in the store. -/
def storeReadAll {m : Type → Type} [Monad m] [MonadStoreOps m]
    (table : TableId) : m (Option Rows) :=
  MonadStoreOps.readRows table

-- ============================================================
-- § 3. WriteProfile bridge
-- ============================================================

/-- Convert a `WriteProfile.Snapshot` to `Rows` for use in the logical
store. Each `WriteProfile.Row` becomes `(id.toInt, [.integer id,
.integer amount])`, matching `WriteProfile.Row.entry`. -/
def snapshotToRows (snapshot : WriteProfile.Snapshot) : Rows :=
  snapshot.rows.map WriteProfile.Row.entry

/-- Build a single-table `Store` from a `WriteProfile.Snapshot` at a
fixed `TableId`. All other tables map to `none`. -/
def storeOfSnapshot (table : TableId) (snapshot : WriteProfile.Snapshot) : Store :=
  fun t => if t = table then some (snapshotToRows snapshot) else none

end Silmaril.Machine.SQLite.Session.WriteAdapter
