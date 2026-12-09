module

import Silmaril.Machine.SQLite.Session.WriteAdapter.Thms

/-! # Write adapter checks: INSERT, UPDATE, DELETE → read in StateT Store Id

Concrete demonstrations of the write adapter operations (`storeInsert`,
`storeDelete`, `storeRead`) composed through `MonadStoreOps` in the
`StateT Store Id` monad. Each example is verified by `decide` or `rfl`.

The examples cover:
* Single insert → read
* Two inserts → read both
* Update (insert-or-replace at the same rowid) → read
* Delete → verify absent
* Multi-step: insert, insert, delete, read surviving and absent keys
* Missing-table fault
* Ascending rowid order maintained by `Rows.upsert`
* WriteProfile ↔ storeInsert agreement (reference check)
* Store frame: writes do not affect other tables

No `sorry`, no new axioms. Standard axioms only. -/

namespace Silmaril.Machine.SQLite.Session.WriteAdapter.Checks

open Silmaril.Machine.SQLite.VirtualMachine.Writable
  (TableId DbId TableKey Rows Store Store.set Row)
open Silmaril.Machine.SQLite.Session.WriteAdapter
open Silmaril.Formats.Sqlite

-- ============================================================
-- Setup
-- ============================================================

private def sampleTable : TableId := ⟨⟨0⟩, ⟨1⟩⟩
private def otherTable : TableId := ⟨⟨0⟩, ⟨99⟩⟩

private def emptyStore : Store :=
  fun t => if t = sampleTable then some [] else none

/-- Run a `StateT Store Id` program and return the computed value. -/
private def eval {α : Type} (prog : StateT Store Id α) (store : Store) : α :=
  (prog.run store).fst

/-- Run a `StateT Store Id` program and read a table from the final store. -/
private def evalStore {α : Type} (prog : StateT Store Id α) (store : Store)
    (table : TableId) : Option Rows :=
  (prog.run store).snd table

-- ============================================================
-- § 1. INSERT → read
-- ============================================================

/-- Insert a row and read it back. -/
example : eval (do
    let _ ← storeInsert sampleTable 1 [Value.integer 1, Value.integer 42]
    storeRead sampleTable 1) emptyStore =
  some [Value.integer 1, Value.integer 42] := by decide

-- ============================================================
-- § 2. Two inserts → read both
-- ============================================================

/-- Two inserts at different rowids, read both back. -/
example : eval (do
    let _ ← storeInsert sampleTable 1 [Value.integer 1, Value.integer 42]
    let _ ← storeInsert sampleTable 2 [Value.integer 2, Value.integer 100]
    let r1 ← storeRead sampleTable 1
    let r2 ← storeRead sampleTable 2
    pure (r1, r2)) emptyStore =
  (some [Value.integer 1, Value.integer 42],
   some [Value.integer 2, Value.integer 100]) := by decide

-- ============================================================
-- § 3. UPDATE (insert-or-replace) → read
-- ============================================================

/-- Insert, then overwrite with a new value at the same rowid, and read
back the updated row. `Rows.upsert` replaces an existing key. -/
example : eval (do
    let _ ← storeInsert sampleTable 1 [Value.integer 1, Value.integer 42]
    let _ ← storeInsert sampleTable 1 [Value.integer 1, Value.integer 99]
    storeRead sampleTable 1) emptyStore =
  some [Value.integer 1, Value.integer 99] := by decide

-- ============================================================
-- § 4. DELETE → read
-- ============================================================

/-- Insert, delete, verify the key is absent. -/
example : eval (do
    let _ ← storeInsert sampleTable 1 [Value.integer 1, Value.integer 42]
    let _ ← storeDelete sampleTable 1
    storeRead sampleTable 1) emptyStore =
  (none : Option Row) := by decide

-- ============================================================
-- § 5. Multi-step: INSERT, INSERT, DELETE, read both
-- ============================================================

/-- Two inserts, delete the first, read both keys. -/
example : eval (do
    let _ ← storeInsert sampleTable 1 [Value.integer 1, Value.integer 42]
    let _ ← storeInsert sampleTable 2 [Value.integer 2, Value.integer 100]
    let _ ← storeDelete sampleTable 1
    let r1 ← storeRead sampleTable 1
    let r2 ← storeRead sampleTable 2
    pure (r1, r2)) emptyStore =
  ((none : Option Row), some [Value.integer 2, Value.integer 100]) := by decide

-- ============================================================
-- § 6. Missing-table fault
-- ============================================================

/-- Writing to a nonexistent table returns a fault, not a silent discard. -/
example : eval (storeInsert (m := StateT Store Id)
    otherTable 1 [Value.integer 1, Value.integer 42]) emptyStore =
  Except.error (WriteFault.missingTable otherTable) := rfl

-- ============================================================
-- § 7. Ascending rowid order: insert out of order, readAll in order
-- ============================================================

/-- After two inserts (rowid 2 before rowid 1), `storeReadAll` returns
both rows in ascending rowid order, maintained by `Rows.upsert`. -/
example : eval (do
    let _ ← storeInsert sampleTable 2 [Value.integer 2, Value.integer 100]
    let _ ← storeInsert sampleTable 1 [Value.integer 1, Value.integer 42]
    storeReadAll sampleTable) emptyStore =
  some [(1, [Value.integer 1, Value.integer 42]),
    (2, [Value.integer 2, Value.integer 100])] := rfl

-- ============================================================
-- § 8. WriteProfile ↔ storeInsert reference check
-- ============================================================

/-- **Reference check:** `WriteProfile.step` insert on the empty snapshot
and `storeInsert` on the equivalent store produce the same rows.

Both paths produce `[(1, [.integer 1, .integer 42])]`. -/
example :
    let wpOutcome := WriteProfile.step WriteProfile.State.empty
      (.edit (.insert (Value.integer 1) (Value.integer 42)))
    snapshotToRows wpOutcome.state.committed =
      [(1, [Value.integer 1, Value.integer 42])] ∧
    evalStore (storeInsert sampleTable 1 [Value.integer 1, Value.integer 42])
      (storeOfSnapshot sampleTable WriteProfile.Snapshot.empty) sampleTable =
    some (snapshotToRows wpOutcome.state.committed) := ⟨rfl, rfl⟩

/-- **Multi-step reference check:** Insert then delete. Both WriteProfile
autocommit path and store adapter path produce an empty table. -/
example :
    let s1 := WriteProfile.step WriteProfile.State.empty
      (.edit (.insert (Value.integer 1) (Value.integer 42)))
    let s2 := WriteProfile.step s1.state (.edit (.delete (Value.integer 1)))
    snapshotToRows s2.state.committed = [] ∧
    evalStore (do
        let _ ← storeInsert sampleTable 1 [Value.integer 1, Value.integer 42]
        storeDelete sampleTable 1)
      (storeOfSnapshot sampleTable WriteProfile.Snapshot.empty) sampleTable =
    some (snapshotToRows s2.state.committed) := ⟨rfl, rfl⟩

-- ============================================================
-- § 9. Store frame
-- ============================================================

/-- Writing `sampleTable` does not change `otherTable`. -/
example :
    let initStore : Store := fun t =>
      if t = sampleTable then some []
      else if t = otherTable then some [(1, [Value.text "secret"])]
      else none
    evalStore (storeInsert sampleTable 1 [Value.integer 1, Value.integer 42])
      initStore otherTable =
    some [(1, [Value.text "secret"])] := rfl

-- ============================================================
-- § 10. Axiom check
-- ============================================================

/--
info: 'Silmaril.Machine.SQLite.Session.WriteAdapter.Store.set_other' does not depend on any axioms
-/
#guard_msgs in
#print axioms Silmaril.Machine.SQLite.Session.WriteAdapter.Store.set_other

/--
info: 'Silmaril.Machine.SQLite.Session.WriteAdapter.storeOfSnapshot_at' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Silmaril.Machine.SQLite.Session.WriteAdapter.storeOfSnapshot_at

/--
info: 'Silmaril.Machine.SQLite.Session.WriteAdapter.snapshotToRows_empty' does not depend on any axioms
-/
#guard_msgs in
#print axioms Silmaril.Machine.SQLite.Session.WriteAdapter.snapshotToRows_empty

end Silmaril.Machine.SQLite.Session.WriteAdapter.Checks
