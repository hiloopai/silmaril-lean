module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Candidate.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Candidate.Survivors

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling

open Silmaril.Relational.ForeignKey (Valid)

variable {d : Store} {id : Int64} {first : Bool} {depth : Nat} {x : Patch d}

/-- Equality of the entire patch, including the edit observed by each edge. -/
theorem candidate_eq_schedule (room : 1 ≤ depth) :
    candidate d id first depth = .ok (schedule d id first room) := by
  rw [candidate, ite_eq_left room]
  rfl

theorem candidate_depth_zero (d : Store) (id : Int64) (first : Bool) :
    candidate d id first 0 = .error .depthLimit := rfl

theorem candidate_ok_iff :
    candidate d id first depth = .ok x ↔ ∃ room : 1 ≤ depth, x = schedule d id first room := by
  by_cases room : 1 ≤ depth
  · rw [candidate_eq_schedule room]; simp [room, eq_comm]
  · simp [candidate, room]

/-- A missing target leaves the whole store unchanged at admitted depth. -/
theorem candidate_absent (ok : candidate d id first depth = .ok x)
    (miss : ∀ p ∈ d.p.rows, target id p = false) : x.after = d := by
  obtain ⟨room, rfl⟩ := candidate_ok_iff.mp ok
  exact Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.schedule_absent
    d id first room miss

/-- Both populations agree up to permutation with the original occurrence filters. -/
theorem candidate_exact (ok : candidate d id first depth = .ok x) : Exact d id x.after := by
  obtain ⟨room, rfl⟩ := candidate_ok_iff.mp ok
  exact sibling_cascade_exact d id first room

theorem candidate_null (ok : candidate d id first depth = .ok x) (c : TableRow model child)
    (h : c.get 0 = .null ∨ c.get 1 = .null) : c ∈ x.after.c.rows ↔ c ∈ d.c.rows := by
  rw [(candidate_exact ok).2.mem_iff, List.mem_filter]
  simp [null_kept d id c h]

/-- Candidate construction alone does not certify the statement premises. -/
theorem candidate_statement (s : Connection Store) {x : Patch s.current.db}
    (ok : candidate s.current.db id first depth = .ok x)
    (on : s.enabled = true) (openTx : s.tx.isSome = true) (mode : s.force = false)
    (tracked : Tracks edges s.current.counters s.current.db) (initial : Valid edges s.current.db) :
    (plan config x).events = [⟨false, 0⟩, ⟨false, 0⟩] ∧
    ∃ t, s.statement x.after (plan config x).events = some t ∧
      t.current.db = x.after ∧ t.tx = s.tx ∧ Valid edges t.current.db ∧
      t.current.counters.pending = 0 ∧ t.commit.isSome = true := by
  obtain ⟨room, rfl⟩ := candidate_ok_iff.mp ok
  exact ⟨clean_events _ id first room initial,
    sibling_statement s id first room on openTx mode tracked initial⟩

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling
