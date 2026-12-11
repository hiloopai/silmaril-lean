module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Defs

import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.Savepoint

open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.Savepoint
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites (Engine)
open Silmaril.Relational.ForeignKey (Edge Valid total_zero_iff)

variable {DB Op : Type} {edges : List (Edge DB)} {force : Bool} {s t : Connection DB}

theorem begin_tracked (on : s.enabled = true)
    (initial : Tracks edges s.current.counters s.current.db) (begun : s.beginTx = some t) :
    Tracked edges s.force t := by
  unfold Connection.beginTx at begun
  split at begun
  · contradiction
  · cases begun
    exact ⟨on, rfl, initial, _, rfl, rfl, by simp [Saved]⟩

theorem save_tracked {root : DB → Option String → Prop} (h : Tracked edges force s root)
    (name : String) : Tracked edges force (s.save name) root := by
  obtain ⟨tx, ht, outer, saved⟩ := h.nested
  simp only [Connection.save, ht]
  refine ⟨h.enabled, h.mode, h.current, _, rfl, outer, ?_⟩
  intro entry mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h.current
  · exact saved entry mem

theorem retained {entries : List (String × Frame DB)}
    (h : Saved edges entries) (name : String) :
    Saved edges (entries.dropWhile (fun entry => entry.1 != name)) :=
  fun x hx => h x (List.dropWhile_subset _ hx)

theorem rollback_tracked (h : Tracked edges force s) (name : String)
    (accepted : s.rollbackTo name = some t) : Tracked edges force t := by
  obtain ⟨tx, ht, outer, frames⟩ := h.nested
  have saved := retained frames name
  cases found : tx.nested.dropWhile (fun entry => entry.1 != name) with
  | nil => simp [Connection.rollbackTo, ht, found, outer] at accepted
  | cons entry rest =>
    simp [Connection.rollbackTo, ht, found] at accepted
    subst t
    rw [found] at saved
    exact ⟨h.enabled, h.mode, saved entry (.head _), _, rfl, outer, saved⟩

theorem release_tracked (h : Tracked edges force s) (name : String)
    (accepted : s.release name = some t) : Tracked edges force t := by
  obtain ⟨tx, ht, outer, frames⟩ := h.nested
  have saved := retained frames name
  cases found : tx.nested.dropWhile (fun entry => entry.1 != name) with
  | nil => simp [Connection.release, ht, found, outer] at accepted
  | cons entry rest =>
    simp [Connection.release, ht, found] at accepted
    subst t
    rw [found] at saved
    exact ⟨h.enabled, h.mode, h.current, _, rfl, outer, fun x hx => saved x (.tail _ hx)⟩

theorem commit_iff {root : DB → Option String → Prop} (h : Tracked edges force s root) :
    s.commit.isSome = true ↔ Valid edges s.current.db := by
  obtain ⟨tx, ht, _⟩ := h.nested
  simp [Connection.commit, ht, h.current.2, ← total_zero_iff]

theorem absent {xs : List (String × Frame DB)} (name : String) :
    xs.dropWhile (fun x => x.1 != name) = [] ↔ ∀ x ∈ xs, x.1 ≠ name := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases eq : x.1 = name <;> simp [eq, ih]

/-- Exact successors at the newest matching name. No zero-debt
hypothesis is needed for either nested operation. -/
theorem nested_hit (tx : Transaction DB) (ht : s.tx = some tx)
    (name : String) (frame : Frame DB) (newer older : List (String × Frame DB))
    (stack : tx.nested = newer ++ (name, frame) :: older)
    (first : ∀ x ∈ newer, x.1 ≠ name) :
    s.rollbackTo name = some { s with
      current := frame
      tx := some { tx with nested := (name, frame) :: older } } ∧
    s.release name = some { s with tx := some { tx with nested := older } } := by
  have suffix : (newer ++ (name, frame) :: older).dropWhile (fun x => x.1 != name) =
      (name, frame) :: older := by
    clear stack
    induction newer with
    | nil => simp
    | cons a xs ih =>
      have miss := first a (.head _)
      have rest := ih (fun x hx => first x (.tail _ hx))
      simp [miss, rest]
  simp [Connection.rollbackTo, Connection.release, ht, stack, suffix]

theorem outsideProfile_iff (e : Engine DB Op) (cmd : Command Op) :
    step e s cmd = .error .outsideProfile ↔
      ¬ (s.enabled = true ∧ ∃ tx, s.tx = some tx ∧ tx.outerName = none) := by
  have guard : (s.enabled && s.tx.any (fun t => t.outerName.isNone)) = true ↔
      s.enabled = true ∧ ∃ tx, s.tx = some tx ∧ tx.outerName = none := by
    cases s.tx <;> simp
  rw [← guard]
  unfold step
  split
  · rename_i h
    obtain ⟨on, tx, ht, outer⟩ := guard.mp h
    simp [advance, on, ht, outer]
    cases cmd with
    | write op => cases w : e.write s op <;> simp [w, Except.mapError]
    | save n => simp
    | rollbackTo n => cases w : s.rollbackTo n <;> simp [w]
    | release n => cases w : s.release n <;> simp [w]
  · simp_all

theorem missing_iff (e : Engine DB Op) (name : String) (tx : Transaction DB)
    (on : s.enabled = true) (ht : s.tx = some tx) (outer : tx.outerName = none) :
    (step e s (.rollbackTo name) = .error (.missing name) ↔ ∀ x ∈ tx.nested, x.1 ≠ name) ∧
    (step e s (.release name) = .error (.missing name) ↔ ∀ x ∈ tx.nested, x.1 ≠ name) := by
  rw [← absent]
  cases found : tx.nested.dropWhile (fun entry => entry.1 != name) <;>
    simp [step, advance, on, ht, outer, Connection.rollbackTo, Connection.release, found]

theorem write_tracked {root : DB → Option String → Prop} (e : Engine DB Op)
    (h : Tracked e.edges force s root) (op : Op) (ok : e.write s op = .ok t) :
    Tracked e.edges force t root := by
  obtain ⟨x, _, gate⟩ := (e.write_iff s t op).mp ok
  have current := statement_tracks e.edges h.enabled h.current gate
  obtain ⟨tx, ht, outer, frames⟩ := h.nested
  simp [Connection.statement, ht, Option.bind_eq_some_iff] at gate
  obtain ⟨_, _, rfl⟩ := gate
  exact ⟨h.enabled, h.mode, current, tx, rfl, outer, frames⟩

theorem step_tracked (e : Engine DB Op) (h : Tracked e.edges force s)
    (cmd : Command Op) (ok : step e s cmd = .ok t) : Tracked e.edges force t := by
  obtain ⟨tx, ht, outer, _⟩ := h.nested
  simp [step, advance, h.enabled, ht, outer] at ok
  cases cmd with
  | write op =>
    cases w : e.write s op <;> simp [w, Except.mapError] at ok
    subst t
    exact write_tracked e h op w
  | save n =>
    cases ok
    exact save_tracked h n
  | rollbackTo n =>
    cases w : s.rollbackTo n <;> simp [w] at ok
    subst t
    exact rollback_tracked h n w
  | release n =>
    cases w : s.release n <;> simp [w] at ok
    subst t
    exact release_tracked h n w

theorem run_tracked (e : Engine DB Op) (h : Tracked e.edges force s)
    (commands : List (Command Op)) (ok : run e s commands = .ok t) :
    Tracked e.edges force t := by
  induction commands generalizing s with
  | nil => cases ok; exact h
  | cons cmd cmds ih =>
    cases w : step e s cmd <;> simp [run, w, bind, Except.bind] at ok
    exact ih (step_tracked e h cmd w) ok

end Silmaril.Proofs.SQLite.Relational.ForeignKey.Savepoint
