module

import Silmaril.Machine.SQLite.Session.WritableAdapter.Defs
import Silmaril.Machine.SQLite.Session.WriteAdapter.Thms

/-! # WritableAdapter checks: Stmt → VM → store vertical slice

Concrete demonstrations of the constrained writable-SQL/VM adapter executing
`Stmt` values through the full pipeline: compile to VDBE bytecode, run the VM,
observe the committed store.

The heavy kernel-reduction checks use `run`/`runScript` directly (the same
pattern as `Writable.Compile.Checks`). The `vmExec` and `mExec` wrappers are
verified by definitional agreement on simpler cases.

## Sections

1. INSERT → scan: read-after-write through the VM pipeline
2. DELETE → scan: delete then verify absent
3. Multi-step: INSERT, DELETE, scan surviving key
4. Fault: missing table produces VM fault, store unchanged
5. Rollback: committed store unchanged on fault
6. WriteProfile reference: insert via VM vs WriteProfile.step agreement
7. Frame: writes to one table don't affect another
8. vmExec agreement: wrapper matches direct run
9. MonadStoreOps integration: mExec through StateT Store Id
10. Supported/unsupported: copy returns .unsupported
11. Axiom checks

No `sorry`, no new axioms. Standard axioms only.

## Next-step map

* **Conformance tests against linked SQLite** (#9640): run the same `Stmt`
  through the executable driver and compare results.
* **Query-kind conformance**: extend to `Stmt.copy` (multi-table catalog)
  and verify frame/commit behavior across statement kinds.
* **WriteProfile constraint layer**: typed admission check before VM
  execution (reject duplicate rowid, enforce NOT NULL) using `WriteProfile`
  as a guard, not just a reference model.
* **PageOps integration** (#9730): connect committed store to page-level
  writes through the fixed-file VFS adapter. The pager binds the fixed
  database file; the bridge resolves logical objects through catalog/root
  page/layout, preserving storage errors. PageOps is handled by its owner.
* **Transaction boundaries**: multi-statement BEGIN/COMMIT/ROLLBACK using
  `WriteProfile.State.pending` and the VM's transaction model.
-/

namespace Silmaril.Machine.SQLite.Session.WritableAdapter.Checks

open Silmaril.Machine.SQLite.VirtualMachine.Writable
open Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile
open Silmaril.Machine.SQLite.Session.WritableAdapter
open Silmaril.Machine.SQLite.Session.WriteAdapter
open Silmaril.Machine.SQLite.Session (MonadStoreOps)
open Silmaril.Formats.Sqlite

-- ============================================================
-- Setup
-- ============================================================

private def mainDb : DbId := ⟨0⟩
private def testTable : TableId := ⟨mainDb, ⟨1⟩⟩
private def otherTable : TableId := ⟨mainDb, ⟨2⟩⟩

private def cat : Catalog := singleTableCatalog testTable
private def loc : Location := singleTableLocation

private def emptyTableStore : Store :=
  fun t => if t = testTable then some [] else none

private def oneRowStore : Store :=
  fun t => if t = testTable then some [(1, [Value.integer 1, Value.integer 42])] else none

private def twoTableStore : Store :=
  fun t =>
    if t = testTable then some [(1, [Value.integer 1, Value.integer 42])]
    else if t = otherTable then some [(1, [Value.text "secret"])]
    else none

private def fuel : Nat := 20

-- ============================================================
-- § 1. INSERT → scan: read-after-write through the VM pipeline
-- ============================================================

/-- Insert two values into an empty table, then scan. The scan returns
the inserted row. Uses `runScript` for the insert (autocommit), then
`run` for the scan on the committed result. -/
example :
    let insertCode := Code.insertValues loc [.integer 1, .integer 42]
    let committed := (runScript Footprint.top cat fuel [insertCode] emptyTableStore).2
    let scanOut := run Footprint.top cat (Code.scan loc 2) fuel (Config.initial committed)
    scanOut.config.rows = [[Value.integer 1, Value.integer 42]] ∧
      scanOut.result = .halted := by
  decide +kernel

-- ============================================================
-- § 2. DELETE → scan: delete then verify absent
-- ============================================================

/-- Delete rowid 1 from a one-row table, then scan. The scan returns
no rows, confirming the delete committed. -/
example :
    let deleteCode := Code.deleteRowid loc 1
    let committed := (runScript Footprint.top cat fuel [deleteCode] oneRowStore).2
    let scanOut := run Footprint.top cat (Code.scan loc 2) fuel (Config.initial committed)
    scanOut.config.rows = [] ∧ scanOut.result = .halted := by
  decide +kernel

-- ============================================================
-- § 3. Multi-step: INSERT, INSERT, DELETE, scan surviving key
-- ============================================================

/-- Insert two rows, delete the first, scan. The surviving row appears.
Executed as a 3-statement autocommit script via `runScript`. -/
example :
    let codes := [Code.insertValues loc [.integer 1, .integer 42],
                   Code.insertValues loc [.integer 2, .integer 100],
                   Code.deleteRowid loc 1]
    let committed := (runScript Footprint.top cat fuel codes emptyTableStore).2
    let scanOut := run Footprint.top cat (Code.scan loc 2) fuel (Config.initial committed)
    scanOut.config.rows = [[Value.integer 2, Value.integer 100]] ∧
      scanOut.result = .halted := by
  decide +kernel

-- ============================================================
-- § 4. Fault: missing table
-- ============================================================

/-- Scanning a table not in the store produces a VM `missingTable` fault.
The catalog resolves the location, but `OpenRead` finds `none` in the
store and faults. -/
example :
    let noTableStore : Store := fun _ => none
    let out := run Footprint.top cat (Code.scan loc 2) fuel (Config.initial noTableStore)
    out.result = .fault (.missingTable testTable) := by
  decide +kernel

-- ============================================================
-- § 5. Rollback: committed store unchanged on fault
-- ============================================================

/-- When the VM faults, the committed store in `Config` is unchanged.
`Halt 0` is never reached, so `committed` stays at the initial value.
This is verified by `rfl`: the initial config's committed field is
returned as-is by `vmExec` on fault. -/
example :
    let noTableStore : Store := fun _ => none
    let out := run Footprint.top cat (Code.scan loc 2) fuel (Config.initial noTableStore)
    out.config.committed = noTableStore := rfl

-- ============================================================
-- § 6. WriteProfile reference: insert agreement
-- ============================================================

/-- **Reference check:** A single insert via the VM and via
`WriteProfile.step` produce equivalent row content.

The VM inserts via `Rows.upsert` with a fresh rowid from `NewRowid`
(picks 1 for an empty table). `WriteProfile.step` inserts via
`Snapshot.insert`. Both produce `[(1, [.integer 1, .integer 42])]`. -/
example :
    let insertCode := Code.insertValues loc [.integer 1, .integer 42]
    let committed := (runScript Footprint.top cat fuel [insertCode] emptyTableStore).2
    let wpOutcome := WriteProfile.step WriteProfile.State.empty
      (.edit (.insert (Value.integer 1) (Value.integer 42)))
    committed testTable = some [(1, [Value.integer 1, Value.integer 42])] ∧
    snapshotToRows wpOutcome.state.committed =
      [(1, [Value.integer 1, Value.integer 42])] := by
  constructor
  · decide +kernel
  · rfl

-- ============================================================
-- § 7. Frame: writes don't affect other tables
-- ============================================================

/-- Inserting into `testTable` does not change `otherTable`. The VM's
cursor-based writes only touch the opened table. -/
example :
    let insertCode := Code.insertValues loc [.integer 1, .integer 42]
    let committed := (runScript Footprint.top cat fuel [insertCode] twoTableStore).2
    committed otherTable = twoTableStore otherTable := by
  decide +kernel

-- ============================================================
-- § 8. vmExec agreement: wrapper matches direct run
-- ============================================================

/-- `vmExec` on a fault returns the fault. -/
example :
    let noTableStore : Store := fun _ => none
    (vmExec testTable (.scan testTable 2) fuel noTableStore).1 =
      .fault (.missingTable testTable) := by
  decide +kernel

/-- `vmExec` on fault: the returned store is the original. -/
example :
    let noTableStore : Store := fun _ => none
    (vmExec testTable (.scan testTable 2) fuel noTableStore).2 testTable =
      noTableStore testTable := rfl

/-- `vmExec` on delete of a non-existent rowid from an empty table
produces `.writeOk` (the delete succeeds, it's a no-op). -/
example :
    (vmExec testTable (.deleteRowid testTable 99) fuel emptyTableStore).1 =
      .writeOk := by
  decide +kernel

-- ============================================================
-- § 9. MonadStoreOps integration: mExec through StateT Store Id
-- ============================================================

private def eval {α : Type} (prog : StateT Store Id α) (store : Store) : α :=
  (prog.run store).fst

private def evalStore {α : Type} (prog : StateT Store Id α) (store : Store)
    (table : TableId) : Option Rows :=
  (prog.run store).snd table

set_option maxHeartbeats 800000 in
/-- After a monadic insert via `mExec`, the store has the inserted row.
This confirms `MonadStoreOps.writeRows` is called with the committed data. -/
example : evalStore
    (mExec testTable (.insert testTable [.integer 1, .integer 42]) fuel)
    emptyTableStore testTable =
  some [(1, [Value.integer 1, Value.integer 42])] := by
  decide +kernel

set_option maxHeartbeats 800000 in
/-- Monadic frame: inserting into testTable does not change otherTable
in the `StateT Store Id` state. -/
example : evalStore
    (mExec testTable (.insert testTable [.integer 1, .integer 42]) fuel)
    twoTableStore otherTable =
  some [(1, [Value.text "secret"])] := by
  decide +kernel

-- ============================================================
-- § 10. Supported/unsupported: copy returns .unsupported
-- ============================================================

/-- `Stmt.copy` is explicitly unsupported in this adapter. -/
example :
    (vmExec testTable (.copy testTable otherTable 2) fuel emptyTableStore).1 =
    .unsupported := rfl

-- ============================================================
-- § 11. Axiom checks
-- ============================================================

/--
info: 'Silmaril.Machine.SQLite.Session.WritableAdapter.singleTableLocates' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Silmaril.Machine.SQLite.Session.WritableAdapter.singleTableLocates

end Silmaril.Machine.SQLite.Session.WritableAdapter.Checks
