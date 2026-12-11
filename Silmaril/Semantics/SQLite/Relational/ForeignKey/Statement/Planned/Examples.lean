module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Planned.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Examples

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.Examples.ThreeEdges

open Silmaril.Relational.ForeignKey (Edit Plan Valid total total_zero_iff)

/-- Remove the old occurrence and insert the new one, keeping all parents. -/
def replaceChild (a b : Nat) (ps : List Nat) :
    Edit single ([some a], ps) ([some b], ps) :=
  .seq (.reverse (.child [] ps (some a))) (.child [] ps (some b))

/-- All three edges observe the same update, including edges with zero delta. -/
def updatePlan (a b : Nat) : Plan a b edges :=
  .cons _ (replaceChild a b _) (.cons _ (replaceChild a b _) (.cons _ (replaceChild a b _) .nil))

theorem planned_seed : origin.statement 1 (updatePlan 0 1).events = some before := by
  rw [Plan.events_eq]
  exact seeded

def plannedAttempt (k : Nat) : Option (Connection Nat) :=
  before.statement k (updatePlan 1 k).events

theorem planned_attempt_eq (k : Nat) : plannedAttempt k = attempt k := by
  rw [plannedAttempt, Plan.events_eq, attempt]

theorem planned_gate (k : Nat) :
    ((plannedAttempt k).isSome = true ↔ Valid (immediateEdges edges) k) ∧
    ∀ t, plannedAttempt k = some t →
      (t.current.db = k ∧ t.tx = before.tx ∧ t.current.counters.pending = total (deferredEdges edges) k) ∧
      (t.commit.isSome = true ↔ Valid (deferredEdges edges) k) :=
  statement_of_plan (s := before) (updatePlan 1 k) rfl rfl rfl ⟨rfl, rfl⟩
    ((total_zero_iff _ _).mp rfl)

end Silmaril.SQLite.Relational.ForeignKey.Examples.ThreeEdges
