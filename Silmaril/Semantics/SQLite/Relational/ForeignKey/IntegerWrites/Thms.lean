module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Generate
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Trace

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites

open Silmaril.Relational.ForeignKey (changes)

theorem Engine.write_iff {DB Command : Type} (e : Engine DB Command) (s t : Connection DB)
    (op : Command) :
    e.write s op = .ok t ↔
      ∃ x, e.generate s.enabled s.force s.current.db op = .ok x ∧
        s.statement (e.after x) (changes e.edges s.current.db (e.after x)) = some t :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Generic.write_iff e s t op

theorem Engine.writeAll_local {DB Command : Type} (e : Engine DB Command) (s t : Connection DB)
    (ops : List Command) (on : s.enabled = true) (ok : e.writeAll s ops = .ok t) :
    LocalWrites e.edges e.editor 0 s t :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Generic.writeAll_local e s t ops on ok

theorem Engine.two_event_gate {DB Command : Type} (e : Engine DB Command) (s : Connection DB)
    (op : Command) (x : e.Candidate s.current.db) (a b : Silmaril.Relational.ForeignKey.Change)
    (generated : e.generate s.enabled s.force s.current.db op = .ok x)
    (events : (e.plan x).events = [a, b])
    (enabled : s.enabled = true) (openTx : s.tx.isSome = true)
    (fresh : s.current.counters.immediate = 0) :
    (e.write s op).isOk = true ↔ s.force = true ∨
      (if a.deferred then 0 else a.delta) + (if b.deferred then 0 else b.delta) = 0 :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Generic.two_event_gate
    e s op x a b generated events enabled openTx fresh

variable (cfg : Config) (s t : Connection Store)

theorem pick_miss {α : Type} (test : α → Bool) (xs : List α) :
    pick test xs = none ↔ ∀ x ∈ xs, test x = false :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.pick_miss test xs

theorem eraseWhere_exact {T : TableSchema Affinity Unit} (d : CheckedTable model sem T)
    (test : TableRow model T → Bool) :
    (TableEdit.eraseWhere d test).after.rows.Perm (d.rows.filter fun r => !test r) :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.eraseWhere_exact d test

theorem schema_valid (d : Store) : SchemaValid d.snapshot.catalog :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.schema_valid d

theorem move_events {d : Store} (x : Move d) :
    (x.plan cfg).events = changes [link cfg.policy] d x.after :=
  (x.plan cfg).events_eq

/-- Both scalar recounts are defined and their signed difference is the
generated delta. No validity assumption on the initial FK is needed. -/
theorem checked_delta {d : Store} (x : Move d) :
    (do
      let before ← checkedCount sem pairs d.c.rows d.p.rows
      let after ← checkedCount sem pairs x.after.c.rows x.after.p.rows
      pure ((after : Int) - before)) = some x.edit.delta := by
  rw [checked_count, checked_count, x.edit.delta_eq]
  rfl

theorem write_iff (op : Op) :
    write cfg s op = .ok t ↔
      ∃ x, generate cfg s.enabled s.force s.current.db op = .ok x ∧
        s.statement x.after (changes [link cfg.policy] s.current.db x.after) = some t :=
  (engine cfg).write_iff s t op

theorem writeAll_local (ops : List Op) (on : s.enabled = true) (ok : writeAll cfg s ops = .ok t) :
    LocalWrites [link cfg.policy] (editor cfg) 0 s t :=
  (engine cfg).writeAll_local s t ops on ok

theorem commit_holds (ops : List Op) (u : Connection Store)
    (initial : Tracks [link cfg.policy] s.current.counters s.current.db)
    (on : s.enabled = true) (written : writeAll cfg s ops = .ok t) (committed : t.commit = some u) :
    fk.holds u.current.db.snapshot.tables u.current.db.c = true :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.commit_holds cfg s t ops u initial on written committed

theorem empty_tracks : Tracks [link cfg.policy] {} Store.empty := by
  exact ⟨rfl, rfl⟩

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
