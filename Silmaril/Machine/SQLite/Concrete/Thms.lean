module

public import Silmaril.Machine.SQLite.Concrete.Defs

/-! # Coherence, singleton lift and framing theorems

Proofs are at most three lines; none requires a separate `Proofs/` module.

**Singleton lift/flatten roundtrip.** `flatten` on a singleton collection
returns the original table's entries at the matching `TableId` and `none`
at every other.

**Framing.** `DatabaseState.set` and `DbCollectionState.set` do not change
entries at keys other than the target.  `flatten` respects collection-level
framing: writing one database does not alter the flat-store projection of
tables in other databases.

**SingleDbConfig coherence.** The single-DB `toStore` agrees with
the direct store at each reachable table. -/

public section

namespace Silmaril.Machine.SQLite.Concrete

open Silmaril.Machine.SQLite.VirtualMachine.Writable

-- ============================================================
-- § 1. DatabaseState.singleton properties
-- ============================================================

theorem DatabaseState.singleton_eq (key : TableKey) (ts : TableState) :
    (DatabaseState.singleton key ts) key = some ts :=
  ite_eq_left rfl

theorem DatabaseState.singleton_ne {key other : TableKey} (h : other ≠ key)
    (ts : TableState) :
    (DatabaseState.singleton key ts) other = none :=
  ite_eq_right h

-- ============================================================
-- § 2. DbCollectionState.singleton properties
-- ============================================================

theorem DbCollectionState.singleton_eq (db : DbId) (ds : DatabaseState) :
    (DbCollectionState.singleton db ds) db = some ds :=
  ite_eq_left rfl

theorem DbCollectionState.singleton_ne {db other : DbId} (h : other ≠ db)
    (ds : DatabaseState) :
    (DbCollectionState.singleton db ds) other = none :=
  ite_eq_right h

-- ============================================================
-- § 3. Flatten / singleton-lift roundtrip
-- ============================================================

theorem flatten_singleTable_eq (db : DbId) (key : TableKey) (ts : TableState) :
    flatten (singleTable db key ts) ⟨db, key⟩ = some ts.entries := by
  simp [flatten, singleTable, DbCollectionState.singleton, DatabaseState.singleton]

theorem flatten_singleTable_other_db {db : DbId} {other : TableId}
    (h : other.db ≠ db) (key : TableKey) (ts : TableState) :
    flatten (singleTable db key ts) other = none := by
  simp [flatten, singleTable, DbCollectionState.singleton, ite_eq_right h]

theorem flatten_singleTable_other_key {db : DbId} {key otherKey : TableKey}
    (h : otherKey ≠ key) (ts : TableState) :
    flatten (singleTable db key ts) ⟨db, otherKey⟩ = none := by
  simp [flatten, singleTable, DbCollectionState.singleton, DatabaseState.singleton, ite_eq_right h]

-- ============================================================
-- § 4. Map-level framing
-- ============================================================

/-! **Map-level framing** concerns the partial-map operations `set` and
`singleton`: updating one key does not affect other keys.  This is distinct
from **evaluator commutation** (how the VDBE `run` commutes with store
restriction / footprint scope), which is provided by the existing `run_frame`
and `trace_frame` theorems in `Writable.Thms`.  Map framing is a prerequisite
for evaluator commutation proofs at the state-model level; the evaluator
theorems assert that `run` preserves committed-store entries outside the
footprint's write set, which ultimately rests on the fact that `Store` (a
function) is pointwise unaffected at keys the executor does not touch. -/

/-- Changing one table in a database does not affect other tables. -/
theorem DatabaseState.set_ne {ds : DatabaseState} {key other : TableKey} (h : other ≠ key)
    (ts : TableState) : (ds.set key ts) other = ds other :=
  ite_eq_right h

/-- Changing one database in a collection does not affect other databases. -/
theorem DbCollectionState.set_ne {cs : DbCollectionState} {db other : DbId} (h : other ≠ db)
    (ds : DatabaseState) : (cs.set db ds) other = cs other :=
  ite_eq_right h

/-- Flatten respects collection-level framing: writing a database does not
change the flat-store projection of tables in other databases. -/
theorem flatten_set_ne_db {cs : DbCollectionState} {db : DbId} {other : TableId}
    (h : other.db ≠ db) (ds : DatabaseState) :
    flatten (cs.set db ds) other = flatten cs other := by
  simp [flatten, DbCollectionState.set, ite_eq_right h]

-- ============================================================
-- § 5. SingleDbConfig coherence
-- ============================================================

/-- The single-DB store agrees with the layered model at a table in the
configured database. -/
theorem SingleDbConfig.toStore_eq (cfg : SingleDbConfig) (key : TableKey)
    (ts : TableState) (h : cfg.tables key = some ts) :
    cfg.toStore ⟨cfg.db, key⟩ = some ts.entries := by
  simp [SingleDbConfig.toStore, flatten, SingleDbConfig.toCollection,
    DbCollectionState.singleton, h]

/-- Tables outside the configured database are absent from the single-DB store. -/
theorem SingleDbConfig.toStore_other_db (cfg : SingleDbConfig) {other : TableId}
    (h : other.db ≠ cfg.db) : cfg.toStore other = none := by
  simp [SingleDbConfig.toStore, flatten, SingleDbConfig.toCollection,
    DbCollectionState.singleton, ite_eq_right h]

end Silmaril.Machine.SQLite.Concrete
