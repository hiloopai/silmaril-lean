module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Savepoint.Nested

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.Savepoint

open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.Savepoint
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites (Engine)
open Silmaril.Relational.ForeignKey (Edge Valid)

variable {DB Op : Type} {edges : List (Edge DB)} {force : Bool} {s t : Connection DB}
  {origin : DB} {outer : Option String}

theorem save_live (on : s.enabled = true) (auto : s.tx = none)
    (zero : s.current.counters = {}) (clean : Valid edges s.current.db) (name : String) :
    Live edges s.force s.current.db (some name) (s.save name) := by
  have init := (tracks_initial edges _).mpr clean
  have current : Tracks edges s.current.counters s.current.db := zero ▸ init
  simp only [Connection.save, auto]
  exact ⟨on, rfl, current, _, rfl, ⟨rfl, rfl, init⟩, by simp [Saved]⟩

theorem begin_live (on : s.enabled = true) (begun : s.beginTx = some t)
    (zero : s.current.counters = {}) (clean : Valid edges s.current.db) :
    Live edges s.force s.current.db none t := by
  have init := (tracks_initial edges _).mpr clean
  have current : Tracks edges s.current.counters s.current.db := zero ▸ init
  unfold Connection.beginTx at begun
  split at begun
  · contradiction
  · cases begun
    exact ⟨on, rfl, current, _, rfl, ⟨rfl, rfl, init⟩, by simp [Saved]⟩

theorem full_rollback (h : Live edges force origin outer s) :
    s.rollback = some (s.finish origin) ∧ Closed edges (s.finish origin) := by
  obtain ⟨tx, ht, ⟨orig, _, initial⟩, _⟩ := h.nested
  subst origin
  exact ⟨by simp [Connection.rollback, ht], h.enabled, rfl, rfl, rfl, initial⟩

theorem outer_hit (tx : Transaction DB) (ht : s.tx = some tx) (name : String)
    (root : tx.outerName = some name) (unshadowed : ∀ x ∈ tx.nested, x.1 ≠ name) :
    s.release name = s.commit ∧
    s.rollbackTo name = some { s with
      current := { db := tx.origin }
      tx := some { tx with nested := [] } } := by
  simp [Connection.release, Connection.rollbackTo, ht, root, (absent name).mpr unshadowed]

/-- For an unshadowed transaction savepoint, the retry policy either
finishes with the current rows or retains the entire input. -/
theorem outer_attempt (e : Engine DB Op) (on : s.enabled = true)
    (tx : Transaction DB) (ht : s.tx = some tx) (name : String)
    (root : tx.outerName = some name) (unshadowed : ∀ x ∈ tx.nested, x.1 ≠ name) :
    (advance e s (.release name)).toOption.getD s =
      if s.current.counters.pending = 0 then s.finish s.current.db else s := by
  have hit := (outer_hit tx ht name root unshadowed).1
  by_cases paid : s.current.counters.pending = 0 <;>
    simp [advance, on, ht, hit, Connection.commit, paid, Except.toOption]

theorem deferred_iff (e : Engine DB Op) (h : Live e.edges force origin outer s)
    (tx : Transaction DB) (ht : s.tx = some tx) (name : String) :
    advance e s (.release name) = .error .deferred ↔
      tx.outerName = some name ∧ (∀ x ∈ tx.nested, x.1 ≠ name) ∧ ¬ Valid e.edges s.current.db := by
  rw [← absent, ← commit_iff h]
  cases found : tx.nested.dropWhile (fun entry => entry.1 != name) with
  | cons _ _ => simp [advance, h.enabled, ht, Connection.release, found]
  | nil =>
    by_cases eq : tx.outerName = some name <;>
      cases gate : s.commit <;> simp [advance, h.enabled, ht, Connection.release, found, eq, gate]

private theorem rollbackTo_live (h : Live edges force origin outer s)
    (name : String) (ok : s.rollbackTo name = some t) : Live edges force origin outer t := by
  obtain ⟨tx, ht, root, frames⟩ := h.nested
  have saved := retained frames name
  cases found : tx.nested.dropWhile (fun entry => entry.1 != name) with
  | nil =>
    simp [Connection.rollbackTo, ht, found] at ok
    obtain ⟨_, rfl⟩ := ok
    exact ⟨h.enabled, h.mode, root.2.2, _, rfl, root, by simp [Saved]⟩
  | cons entry rest =>
    simp [Connection.rollbackTo, ht, found] at ok
    subst t
    rw [found] at saved
    exact ⟨h.enabled, h.mode, saved entry (.head _), _, rfl, root, saved⟩

private theorem release_live (h : Live edges force origin outer s)
    (name : String) (ok : s.release name = some t) :
    Live edges force origin outer t ∨ Closed edges t := by
  obtain ⟨tx, ht, root, frames⟩ := h.nested
  have saved := retained frames name
  cases found : tx.nested.dropWhile (fun entry => entry.1 != name) with
  | nil =>
    simp [Connection.release, ht, found] at ok
    obtain ⟨_, gate⟩ := ok
    have valid := commit_valid edges h.current gate
    simp [Connection.commit] at gate
    obtain ⟨_, rfl⟩ := gate
    exact .inr ⟨h.enabled, rfl, rfl, rfl, (tracks_initial edges _).mpr valid⟩
  | cons entry rest =>
    simp [Connection.release, ht, found] at ok
    subst t
    rw [found] at saved
    exact .inl ⟨h.enabled, h.mode, h.current, _, rfl, root, fun x hx => saved x (.tail _ hx)⟩

theorem advance_preserves (e : Engine DB Op) (h : Live e.edges force origin outer s)
    (cmd : Command Op) (ok : advance e s cmd = .ok t) :
    Live e.edges force origin outer t ∨ Closed e.edges t := by
  obtain ⟨tx, ht, _⟩ := h.nested
  simp [advance, h.enabled, ht] at ok
  cases cmd with
  | write op =>
    cases w : e.write s op <;> simp [w, Except.mapError] at ok
    subst t
    exact .inl (write_tracked e h op w)
  | save n =>
    cases ok
    exact .inl (save_tracked h n)
  | rollbackTo n =>
    cases w : s.rollbackTo n <;> simp [w] at ok
    subst t
    exact .inl (rollbackTo_live h n w)
  | release n =>
    cases w : s.release n <;> simp [w] at ok
    subst t
    exact release_live h n w

theorem attempts_preserve (e : Engine DB Op) (cmds : List (Command Op))
    (h : Live e.edges force origin outer s ∨ Closed e.edges s) :
    let t := cmds.foldl (fun u cmd => (advance e u cmd).toOption.getD u) s
    Live e.edges force origin outer t ∨ Closed e.edges t := by
  induction cmds generalizing s with
  | nil => exact h
  | cons cmd cmds ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with live | closed
    · cases w : advance e s cmd with
      | error _ => exact .inl live
      | ok _ => exact advance_preserves e live cmd w
    · simp [advance, closed.2.1]
      exact .inr closed

end Silmaril.Proofs.SQLite.Relational.ForeignKey.Savepoint
