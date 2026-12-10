module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Generate

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
open Silmaril.Relational.ForeignKey (changes)

variable (cfg : Config) (s t : Connection Store)

theorem write_iff (op : Op) :
    write cfg s op = .ok t ↔
      ∃ x, generate cfg s.enabled s.force s.current.db op = .ok x ∧
        s.statement x.after (changes [link cfg.policy] s.current.db x.after) = some t := by
  unfold write
  cases gen : generate cfg s.enabled s.force s.current.db op with
  | error err => simp [bind, Except.bind]
  | ok x =>
    simp [bind, Except.bind, (x.plan cfg).events_eq]
    split <;> simp_all [pure, Except.pure]

private theorem enabled {d : Store} {events}
    (h : s.statement d events = some t) : t.enabled = s.enabled := by
  simp [Connection.statement, Option.bind_eq_some_iff] at h
  grind [Connection.finish]

theorem writeAll_local (ops : List Op) (on : s.enabled = true) (ok : writeAll cfg s ops = .ok t) :
    LocalWrites [link cfg.policy] (editor cfg) 0 s t := by
  suffices ∀ (ops : List Op) (u : Connection Store), u.enabled = true →
      LocalWrites [link cfg.policy] (editor cfg) 0 s u → writeAll cfg u ops = .ok t →
      LocalWrites [link cfg.policy] (editor cfg) 0 s t from this ops s on (.nil _) ok
  intro commands
  induction commands with
  | nil =>
    intro u _ history h
    cases h
    exact history
  | cons op ops ih =>
    intro u on history h
    simp only [writeAll, List.foldlM_cons] at h
    cases w : write cfg u op with
    | error err => simp [w, bind, Except.bind] at h
    | ok v =>
      obtain ⟨x, gen, gate⟩ := (write_iff cfg u v op).mp w
      have ran : runEdits (editor cfg u.enabled u.force) 0 u.current.db op = some x.after := by
        simp [runEdits, editor, gen, Except.toOption]
      have next : LocalWrites [link cfg.policy] (editor cfg) 0 s v :=
        .step history on ran (x.plan cfg) (by rwa [(x.plan cfg).events_eq])
      exact ih v ((enabled u v gate).trans on) next (by simpa [w, writeAll, bind, Except.bind] using h)

theorem commit_holds (ops : List Op) (u : Connection Store)
    (initial : Tracks [link cfg.policy] s.current.counters s.current.db)
    (on : s.enabled = true) (written : writeAll cfg s ops = .ok t) (committed : t.commit = some u) :
    fk.holds u.current.db.snapshot.tables u.current.db.c = true := by
  have valid := localWrites_commit_valid initial (writeAll_local cfg s t ops on written) committed
  exact (catalog_satisfied _).mpr (valid (link cfg.policy) (by simp))

theorem pick_miss {α : Type} (test : α → Bool) (xs : List α) :
    pick test xs = none ↔ ∀ x ∈ xs, test x = false := by
  induction xs with
  | nil => simp [pick]
  | cons r rs ih => cases h : test r <;> simp [pick, h, ih]

theorem schema_valid (d : Store) : SchemaValid d.snapshot.catalog := by
  intro name schema found key mem
  simp only [Snapshot.catalog, Store.snapshot, Silmaril.Relational.Database.Packed.catalog] at found
  split at found
  · cases found
    change key ∈ [fk] at mem
    simp only [List.mem_singleton] at mem
    subst key
    refine ⟨parent, [], ?_, ?_⟩
    · rfl
    · simp [resolved]
  · split at found
    · cases found
      exact False.elim (List.not_mem_nil mem)
    · contradiction

end Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites
