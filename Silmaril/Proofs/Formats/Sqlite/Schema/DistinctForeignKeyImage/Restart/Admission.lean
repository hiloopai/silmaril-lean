module

public import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Thms
import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart

open Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage
open Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart
open Silmaril.SQLite.Relational.ForeignKey IntegerWrites
open Silmaril.Relational.ForeignKey (total_zero_iff)

variable (a : Profile) (s t : Connection Distinct.Store)

theorem begin_iff :
    begin? a s = some t ↔ Savepoint.Closed (Distinct.engine a.timing).edges s ∧
      t = fresh s.current.db := by
  rcases s with ⟨⟨db, k⟩, on, force, tx⟩
  simp only [begin?, Savepoint.Closed, tracks_initial, ← total_zero_iff]
  split
  · rename_i h
    obtain ⟨rfl, rfl, rfl, zero⟩ := h
    cases tx <;> simp [Connection.beginTx, closed, fresh, zero, eq_comm]
  · simp_all

theorem reports_iff (db : Distinct.Store) :
    (∀ n, a.reports db n = some []) ↔ db.snapshot.ForeignKeysValid := by
  have per (n : Distinct.Name) : a.reports db n = some [] ↔
      Distinct.rel.Holds db.c.rows (db.atParent n).rows :=
    diagnostics_empty_iff _ _ _ _ _ _ _ _ (a.resolved n db).1 (a.resolved n db).2.2.1
  rw [Distinct.catalog_iff a.timing]
  simp only [Silmaril.Relational.ForeignKey.Valid, Distinct.engine, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · intro h
    exact ⟨(per .p).mp (h .p), (per .q).mp (h .q)⟩
  · rintro ⟨p, q⟩ (_ | _)
    · exact (per .p).mpr p
    · exact (per .q).mpr q

theorem pending_untracked (empty : ∀ n, a.reports s.current.db n = some [])
    (pending : s.current.counters.pending ≠ 0) :
    ¬ Tracks (Distinct.engine a.timing).edges s.current.counters s.current.db ∧
      s.commit = none := by
  have valid := (Distinct.catalog_iff a.timing _).mp ((reports_iff a _).mp empty)
  have zero := (total_zero_iff _ _).mpr valid
  exact ⟨fun h => pending (h.2.trans (congrArg Int.ofNat zero)), by simp [Connection.commit, pending]⟩

end Silmaril.Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage.Restart
