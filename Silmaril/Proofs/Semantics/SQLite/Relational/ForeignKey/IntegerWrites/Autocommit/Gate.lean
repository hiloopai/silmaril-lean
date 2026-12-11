module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Autocommit

open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
open Silmaril.Relational.ForeignKey (Edge Valid changes)

variable {DB Op : Type}

/-- Each edge contributes zero in its own timing class when both endpoints hold. -/
private theorem clean_fold (edges : List (Edge DB)) {a b : DB}
    (before : Valid edges a) (after : Valid edges b) :
    (changes edges a b).foldl (Counters.add false) {} = {} := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have ha : e.count a = 0 := (e.relation.count_zero_iff _ _).mpr (before e (by simp))
    have hb : e.count b = 0 := (e.relation.count_zero_iff _ _).mpr (after e (by simp))
    have tail := ih (fun i hi => before i (.tail _ hi)) (fun i hi => after i (.tail _ hi))
    cases h : e.deferred <;> simpa [changes, ha, hb, Counters.add, h] using tail

theorem write_autocommit_iff (e : Engine DB Op) (s t : Connection DB) (op : Op)
    (x : e.Candidate s.current.db)
    (on : s.enabled = true) (mode : s.force = false) (auto : s.tx = none)
    (zero : s.current.counters = {}) (clean : Valid e.edges s.current.db)
    (generated : e.generate true false s.current.db op = .ok x) :
    e.write s op = .ok t ↔ Valid e.edges (e.after x) ∧ t = s.finish (e.after x) := by
  rw [e.write_iff, on, mode, generated]
  simp only [Except.ok.injEq, exists_eq_left']
  constructor
  · intro gate
    have initial : Tracks e.edges s.current.counters s.current.db := by
      rw [zero, tracks_initial]
      exact clean
    have tracked := statement_tracks e.edges on initial gate
    simp [Connection.statement, auto, Option.bind_eq_some_iff] at gate
    obtain ⟨_, _, _, rfl⟩ := gate
    exact ⟨(tracks_initial _ _).mp tracked, rfl⟩
  · rintro ⟨valid, rfl⟩
    simp [Connection.statement, account, on, mode, auto, zero,
      clean_fold e.edges clean valid, Counters.pending]

end Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Autocommit
