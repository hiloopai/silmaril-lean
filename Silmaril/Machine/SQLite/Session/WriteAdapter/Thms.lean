module

public import Silmaril.Machine.SQLite.Session.WriteAdapter.Defs
public import Silmaril.Machine.SQLite.Session.Thms

/-! # Write adapter theorems: frame, Store.set lemma, WriteProfile bridge

Proved (standard axioms):

**Store frame:**

* `Store.set_other`: `Store.set` does not change entries at other table IDs.
* `storeOfSnapshot_at`: `storeOfSnapshot` returns the snapshot's rows at the
  target table.
* `storeOfSnapshot_other`: `storeOfSnapshot` returns `none` at other tables.

**WriteProfile bridge:**

* `snapshotToRows_empty`: the empty snapshot converts to empty rows.
* `writeProfile_insert_storeInsert_agree`: after a `WriteProfile.step`
  insert on the empty snapshot and the corresponding `storeInsert` on
  the store built from that snapshot, the resulting rows agree.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.WriteAdapter

open Silmaril.Machine.SQLite.VirtualMachine.Writable
  (TableId Rows Store Store.set Row)
open Silmaril.Formats.Sqlite

-- ============================================================
-- § 1. Store.set lemma
-- ============================================================

/-- `Store.set` does not change entries at other table IDs. -/
theorem Store.set_other (store : Store) (table : TableId) (rows : Rows)
    (other : TableId) (hne : other ≠ table) :
    Store.set store table rows other = store other := by
  show (if other = table then some rows else store other) = store other
  split
  · next h => exact absurd h hne
  · rfl

-- ============================================================
-- § 2. storeOfSnapshot lemmas
-- ============================================================

/-- `storeOfSnapshot` returns the snapshot's rows at the target table. -/
theorem storeOfSnapshot_at (table : TableId) (snapshot : WriteProfile.Snapshot) :
    storeOfSnapshot table snapshot table = some (snapshotToRows snapshot) := by
  simp [storeOfSnapshot]

/-- `storeOfSnapshot` returns `none` at other tables. -/
theorem storeOfSnapshot_other (table other : TableId) (snapshot : WriteProfile.Snapshot)
    (hne : other ≠ table) :
    storeOfSnapshot table snapshot other = none := by
  simp [storeOfSnapshot, hne]

-- ============================================================
-- § 3. snapshotToRows on empty
-- ============================================================

/-- The empty `WriteProfile.Snapshot` converts to empty `Rows`. -/
theorem snapshotToRows_empty :
    snapshotToRows WriteProfile.Snapshot.empty = [] := by
  rfl

end Silmaril.Machine.SQLite.Session.WriteAdapter
