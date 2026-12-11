module

public import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart.Defs
public import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart.Admission

/-! Recovery conditional on a still-open transaction with known origin.
There is no transition from an engine error to a connection. -/

public section

namespace Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart

open Integrity.WholeImage (Snapshot)
open Silmaril.SQLite.Relational.ForeignKey IntegerWrites

variable (a : Profile) (s t : Connection Distinct.Store)

theorem reports_iff (db : Distinct.Store) :
    (∀ n, a.reports db n = some []) ↔ db.snapshot.ForeignKeysValid :=
  Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart.reports_iff a db

/-- Row diagnostics alone cannot show that an open connection tracks. -/
theorem pending_untracked (empty : ∀ n, a.reports s.current.db n = some [])
    (pending : s.current.counters.pending ≠ 0) :
    ¬ Tracks (Distinct.engine a.timing).edges s.current.counters s.current.db ∧
      s.commit = none :=
  Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart.pending_untracked a s empty pending

theorem begin_iff :
    begin? a s = some t ↔ Savepoint.Closed (Distinct.engine a.timing).edges s ∧
      t = fresh s.current.db :=
  Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart.begin_iff a s t

theorem counters_refused (h : s.current.counters ≠ {}) : begin? a s = none := by
  simp [begin?, h]

theorem swap_begin : begin? a.swap s = begin? a s := by
  unfold begin?
  rw [(a.swapped .p).2.2.2.2]

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {snap : Snapshot file limits}
variable (b : Bound snap)

/-- Full ROLLBACK restores this image's rows and clears every counter,
the override and the stack. The current frame need not track. -/
theorem rollback_exact (on : s.enabled = true) (origin : s.tx.map Transaction.origin = some b.db) :
    s.rollback = some (closed b.db) := by
  obtain ⟨tx, ht, ho⟩ := Option.map_eq_some_iff.mp origin
  simp [Connection.rollback, Connection.finish, closed, ht, ho, on]

/-- A dirty origin is restored too, but cannot start a tracked run. -/
theorem rollback_begin_iff (on : s.enabled = true) (origin : s.tx.map Transaction.origin = some b.db) :
    (s.rollback.bind (begin? b.profile)) = some t ↔
      b.db.snapshot.ForeignKeysValid ∧ t = fresh b.db := by
  rw [rollback_exact s b on origin, Option.bind_some, begin_iff]
  simp [Savepoint.Closed, closed, tracks_initial, ← Distinct.catalog_iff]

theorem dirty_refused (on : s.enabled = true) (origin : s.tx.map Transaction.origin = some b.db)
    (dirty : ¬ b.db.snapshot.ForeignKeysValid) :
    s.rollback.bind (begin? b.profile) = none := by
  cases h : s.rollback.bind (begin? b.profile) with
  | none => rfl
  | some u => exact False.elim (dirty ((rollback_begin_iff s u b on origin).mp h).1)

theorem fresh_live (clean : b.db.snapshot.ForeignKeysValid) :
    Savepoint.Live b.engine.edges false b.db none (fresh b.db) :=
  Savepoint.begin_live (s := closed b.db) rfl rfl rfl ((Distinct.catalog_iff b.profile.timing _).mp clean)

/-- Use a tracked prefix only to identify the clean origin. Retention
of that open transaction's origin and the enabled flag across a gap
must be supplied independently of the statement or commit outcome. -/
theorem retained_restart (pre : Connection Distinct.Store)
    (live : Savepoint.Live b.engine.edges false b.db none pre)
    (on : s.enabled = true) (retained : s.tx.map Transaction.origin = pre.tx.map Transaction.origin) :
    s.rollback.bind (begin? b.profile) = some (fresh b.db) := by
  obtain ⟨tx, ht, ⟨ho, _, tracked⟩, _⟩ := live.nested
  apply (rollback_begin_iff s _ b on (by simp [retained, ht, ho])).mpr
  exact ⟨b.zero_tracks_iff.mp (ho ▸ tracked), rfl⟩

/-- Only a successful restarted history is covered. -/
theorem restarted_commit (on : s.enabled = true) (origin : s.tx.map Transaction.origin = some b.db)
    (restart : s.rollback.bind (begin? b.profile) = some t)
    (ops : List Distinct.Op) (u v : Connection Distinct.Store)
    (run : b.engine.writeAll t ops = .ok u) (commit : u.commit = some v) :
    v.current.db.snapshot.ForeignKeysValid := by
  obtain ⟨clean, rfl⟩ := (rollback_begin_iff s t b on origin).mp restart
  exact b.commit_catalog _ _ _ ops rfl clean rfl run commit

end Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart
