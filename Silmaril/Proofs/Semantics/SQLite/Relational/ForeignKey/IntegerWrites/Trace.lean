module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Generate

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
open Silmaril.Relational.ForeignKey (changes)

namespace Generic

variable {DB Command : Type} (e : Engine DB Command) (s t : Connection DB)

theorem write_iff (op : Command) :
    e.write s op = .ok t ↔
      ∃ x, e.generate s.enabled s.force s.current.db op = .ok x ∧
        s.statement (e.after x) (changes e.edges s.current.db (e.after x)) = some t := by
  unfold Engine.write
  cases gen : e.generate s.enabled s.force s.current.db op with
  | error err => simp [bind, Except.bind]
  | ok x =>
    simp [bind, Except.bind, (e.plan x).events_eq]
    split <;> simp_all [pure, Except.pure]

private theorem enabled {d : DB} {events}
    (h : s.statement d events = some t) : t.enabled = s.enabled := by
  simp [Connection.statement, Option.bind_eq_some_iff] at h
  grind [Connection.finish]

theorem writeAll_local (ops : List Command) (on : s.enabled = true) (ok : e.writeAll s ops = .ok t) :
    LocalWrites e.edges e.editor 0 s t := by
  suffices ∀ (ops : List Command) (u : Connection DB), u.enabled = true →
      LocalWrites e.edges e.editor 0 s u → e.writeAll u ops = .ok t →
      LocalWrites e.edges e.editor 0 s t from this ops s on (.nil _) ok
  intro commands
  induction commands with
  | nil =>
    intro u _ history h
    cases h
    exact history
  | cons op ops ih =>
    intro u on history h
    simp only [Engine.writeAll, List.foldlM_cons] at h
    cases w : e.write u op with
    | error err => simp [w, bind, Except.bind] at h
    | ok v =>
      obtain ⟨x, gen, gate⟩ := (write_iff e u v op).mp w
      have ran : runEdits (e.editor u.enabled u.force) 0 u.current.db op = some (e.after x) := by
        simp [runEdits, Engine.editor, gen, Except.toOption]
      have next : LocalWrites e.edges e.editor 0 s v :=
        .step history on ran (e.plan x) (by rwa [(e.plan x).events_eq])
      exact ih v ((enabled u v gate).trans on) next (by simpa [w, Engine.writeAll, bind, Except.bind] using h)

theorem two_event_gate
    (op : Command) (x : e.Candidate s.current.db) (a b : Silmaril.Relational.ForeignKey.Change)
    (generated : e.generate s.enabled s.force s.current.db op = .ok x)
    (events : (e.plan x).events = [a, b])
    (enabled : s.enabled = true) (openTx : s.tx.isSome = true)
    (fresh : s.current.counters.immediate = 0) :
    (e.write s op).isOk = true ↔ s.force = true ∨
      (if a.deferred then 0 else a.delta) + (if b.deferred then 0 else b.delta) = 0 := by
  simp only [Engine.write, generated, bind, Except.bind, events]
  by_cases ok : (if a.deferred then 0 else a.delta) + (if b.deferred then 0 else b.delta) = 0
  all_goals cases ha : a.deferred <;> cases hb : b.deferred <;> cases hf : s.force <;>
    simp_all [Connection.statement, account, Counters.add,
      pure, Except.pure, Except.isOk, Except.toBool]

end Generic

variable (cfg : Config) (s t : Connection Store)

theorem commit_holds (ops : List Op) (u : Connection Store)
    (initial : Tracks [link cfg.policy] s.current.counters s.current.db)
    (on : s.enabled = true) (written : writeAll cfg s ops = .ok t) (committed : t.commit = some u) :
    fk.holds u.current.db.snapshot.tables u.current.db.c = true := by
  have valid := localWrites_commit_valid initial (Generic.writeAll_local (engine cfg) s t ops on written) committed
  exact (catalog_satisfied _).mpr (valid (link cfg.policy) (by simp))

theorem pick_miss {α : Type} (test : α → Bool) (xs : List α) :
    pick test xs = none ↔ ∀ x ∈ xs, test x = false := by
  induction xs with
  | nil => simp [pick]
  | cons r rs ih => cases h : test r <;> simp [pick, h, ih]

theorem eraseWhere_exact {T : TableSchema Affinity Unit} (d : CheckedTable model sem T)
    (test : TableRow model T → Bool) :
    (TableEdit.eraseWhere d test).after.rows.Perm (d.rows.filter fun r => !test r) := by
  fun_induction TableEdit.eraseWhere d test with
  | case1 d missed =>
    have all := (pick_miss _ _).mp missed
    rw [List.filter_eq_self.mpr (by simpa using all)]
    exact .refl _
  | case2 d x hit removed ih =>
    have rest := x.perm.filter (fun r => !test r)
    simp [x.hit] at rest
    exact ih.trans rest.symm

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
