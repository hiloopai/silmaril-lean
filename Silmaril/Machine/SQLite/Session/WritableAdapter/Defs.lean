module

public import Silmaril.Machine.SQLite.Session.WriteAdapter.Defs
public import Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile.Defs

/-! # Constrained writable-SQL/VM adapter

Connects the constrained statement language (`Stmt`) from `Writable.Compile`
to the session's `MonadStoreOps` through the full VM pipeline:

    Stmt → Code.* (compile) → run (VM execute) → MonadStoreOps (store access)

The adapter provides a thin bridge: compile a `Stmt` to VDBE bytecode, run it
on a single-table store built from `MonadStoreOps`, and write back the
committed result. Each statement executes as an autocommit unit:
`Halt 0` publishes the working store as committed; a fault or nonzero halt
leaves the committed store unchanged (implicit rollback).

## Supported forms

* `Stmt.scan table width` — SELECT: read all rows from one table, returned
  in `config.rows` after `Halt 0`.
* `Stmt.insert table values` — INSERT VALUES: insert with a fresh rowid
  (`NewRowid`), store via `OP_Insert` → `Rows.upsert`.
* `Stmt.deleteRowid table key` — DELETE WHERE rowid = key: seek and delete
  via `OP_SeekRowid` + `OP_Delete` → `Rows.erase`.

## Unsupported forms (explicit omissions)

* `Stmt.copy` — INSERT…SELECT requires two catalog locations; use the pure
  `runScript` interface directly.
* **UPDATE** — not in `Stmt`. SQLite implements UPDATE as DELETE + INSERT at
  the btree layer; the VDBE has no `OP_Update`. The `WriteProfile` models
  typed UPDATE as `Edit.update`; that path is a reference model, not a VM
  execution path.

## Semantic notes

* **INSERT** uses `Rows.upsert` (insert-or-replace at ascending rowid
  position). The `WriteProfile.Snapshot.insert` rejects duplicate rowids.
  These are intentionally different: the VM models SQLite's upsert behavior;
  the WriteProfile models a typed constraint that rejects duplicates.
* **Rollback** is implicit: a VM fault leaves `Config.committed` unchanged.
  There is no journal; the correspondence between `commit` events and
  journal deletion is a separate concern.

## Conformance against linked SQLite

Conformance tests against SQLite's compiled programs require the executable
from #9640 and are separate from this adapter.

## Coordination

* #9640 — executable driver (conformance tests)
* #9730 — PageOps adapter (VFS/paging layer, not needed for logical store)
* #9716 — MonadVfs (data-plane VFS operations, below this layer)
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.WritableAdapter

open Silmaril.Machine.SQLite.VirtualMachine.Writable
open Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile
open Silmaril.Machine.SQLite.Session (MonadStoreOps)
open Silmaril.Formats.Sqlite

-- ============================================================
-- § 1. Single-table catalog
-- ============================================================

/-- A catalog that resolves a single table at slot 0, root 1. All other
(slot, root) pairs resolve to `none`. Sufficient for single-table
scan/insert/delete statements. -/
def singleTableCatalog (table : TableId) : Catalog where
  slot s := if s = 0 then some table.db else none
  root db r := if db = table.db ∧ r = 1 then some table.key else none

/-- The fixed location at which `singleTableCatalog` places its table. -/
def singleTableLocation : Location := ⟨0, 1⟩

/-- `singleTableCatalog` resolves the fixed location to the given table. -/
theorem singleTableLocates (table : TableId) :
    Locates (singleTableCatalog table) singleTableLocation table := by
  refine ⟨by decide, ?_⟩
  simp [Catalog.resolve, singleTableCatalog, singleTableLocation]

-- ============================================================
-- § 2. Compile supported statements
-- ============================================================

/-- Compile a `Stmt` to a `RawProgram` at a fixed location. Returns `none`
for `Stmt.copy` (multi-table, unsupported in this adapter). -/
def compileStmt (location : Location) : Stmt → Option RawProgram
  | .scan _ width => some (Code.scan location width)
  | .insert _ values => some (Code.insertValues location values)
  | .deleteRowid _ key => some (Code.deleteRowid location key)
  | .copy .. => none

-- ============================================================
-- § 3. Execution result
-- ============================================================

/-- The result of executing a statement through the VM adapter. -/
inductive ExecResult where
  /-- Scan completed successfully, returning accumulated rows. -/
  | scanRows (rs : List Row)
  /-- Write (insert or delete) committed successfully. -/
  | writeOk
  /-- The VM faulted (missing table, type error, policy denial, etc.).
  The committed store is unchanged (implicit rollback). -/
  | fault (f : Fault)
  /-- The fuel-bounded loop exhausted its budget without reaching `Halt`. -/
  | exhausted
  /-- The statement form is not supported by this adapter (`Stmt.copy`). -/
  | unsupported
  deriving DecidableEq

-- ============================================================
-- § 4. Pure VM execution
-- ============================================================

/-- Execute a single-table statement through the full VM pipeline (pure).

Compiles the statement to VDBE bytecode, builds a `Config` from the given
store, and runs the program with fuel. On `Halt 0` (success), returns the
result and the committed store. On fault or exhaustion, returns the error
and the original store (implicit rollback). -/
def vmExec (table : TableId) (stmt : Stmt) (fuel : Nat) (store : Store) :
    ExecResult × Store :=
  let cat := singleTableCatalog table
  let loc := singleTableLocation
  match compileStmt loc stmt with
  | none => (.unsupported, store)
  | some code =>
    let outcome := run Footprint.top cat code fuel (Config.initial store)
    match outcome.result with
    | .halted =>
      match stmt with
      | .scan .. => (.scanRows outcome.config.rows, outcome.config.committed)
      | _ => (.writeOk, outcome.config.committed)
    | .fault f => (.fault f, store)
    | .exhausted => (.exhausted, store)

-- ============================================================
-- § 5. Monadic VM execution through MonadStoreOps
-- ============================================================

/-- Execute a single-table statement through the VM pipeline in a
`MonadStoreOps` monad. Reads the target table from the store, runs
the VM, and writes back the committed result on success.

The store is built from a single `readRows` call; all other tables
map to `none` in the VM's view. The VM's `Config.committed` for the
target table is written back via `writeRows` on success. -/
def mExec {m : Type → Type} [Monad m] [MonadStoreOps m]
    (table : TableId) (stmt : Stmt) (fuel : Nat) : m ExecResult := do
  let maybeRows ← MonadStoreOps.readRows table
  let store : Store := fun t => if t = table then maybeRows else none
  let (result, store') := vmExec table stmt fuel store
  match result with
  | .writeOk =>
    match store' table with
    | some rows => MonadStoreOps.writeRows table rows
    | none => pure ()
    pure .writeOk
  | other => pure other

end Silmaril.Machine.SQLite.Session.WritableAdapter
