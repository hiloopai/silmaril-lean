module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Control

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey

open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.Relational.ForeignKey (Edge changes total Valid total_zero_iff)

variable {DB : Type} (edges : List (Edge DB))

private theorem balance (a b : DB) (force : Bool) (k : Counters) :
    let next := (changes edges a b).foldl (Counters.add force) k
    next.immediate + next.pending + total edges a = k.immediate + k.pending + total edges b := by
  induction edges generalizing k with
  | nil => rfl
  | cons e es ih =>
    let k' := k.add force ⟨e.deferred, (e.count b : Int) - e.count a⟩
    have step : k'.immediate + k'.pending + e.count a = k.immediate + k.pending + e.count b := by
      unfold k' Counters.add Counters.pending
      cases force <;> split <;> simp <;> omega
    have tail := ih k'
    change let next := (changes es a b).foldl (Counters.add force) k'
           next.immediate + next.pending + ↑(e.count a + total es a) =
             k.immediate + k.pending + ↑(e.count b + total es b)
    dsimp only at tail ⊢
    omega

theorem account_tracks {a b : DB} {k next : Counters} {force : Bool}
    (h : Tracks edges k a) (accepted : account true force k (changes edges a b) = some next) :
    Tracks edges next b := by
  have invariant := balance edges a b force k
  simp [account] at accepted
  unfold Tracks at *
  grind

theorem statement_tracks {s t : Connection DB} {b : DB}
    (on : s.enabled = true) (h : Tracks edges s.current.counters s.current.db)
    (accepted : s.statement b (changes edges s.current.db b) = some t) :
    Tracks edges t.current.counters t.current.db := by
  unfold Connection.statement at accepted
  rw [on] at accepted
  cases eq : account true s.force s.current.counters (changes edges s.current.db b) with
  | none => simp [eq] at accepted
  | some k =>
    have tracked := account_tracks edges h eq
    simp [eq] at accepted
    unfold Tracks at *
    grind [Connection.finish, Counters.pending]

theorem commit_valid {s t : Connection DB}
    (h : Tracks edges s.current.counters s.current.db) (accepted : s.commit = some t) :
    Valid edges t.current.db := by
  rw [← total_zero_iff]
  simp [Connection.commit] at accepted
  unfold Tracks at h
  grind [Connection.finish]

theorem writes_commit_valid {Edit : Type} {edit : Bool → Bool → DB → Edit → Option (DB × List Edit)}
    {depth : Nat} {s t u : Connection DB}
    (initial : Tracks edges s.current.counters s.current.db)
    (writes : Writes edges edit depth s t) (accepted : t.commit = some u) :
    Valid edges u.current.db := by
  have tracked : Tracks edges t.current.counters t.current.db := by
    clear accepted
    induction writes with
    | nil => exact initial
    | step _ on step ih =>
      obtain ⟨_, _, ok⟩ := step
      exact statement_tracks edges on ih ok
  exact commit_valid edges tracked accepted

end Silmaril.Proofs.SQLite.Relational.ForeignKey
