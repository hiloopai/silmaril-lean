module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Examples

/-! One child key and three fixed parent populations. The state is the child
value. Candidates are supplied directly to the abstract statement gate. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.Examples.ThreeEdges

open Silmaril.Relational.ForeignKey (Edge Valid total changes total_zero_iff)

def parent (deferred : Bool) (keys : List Nat) : Edge Nat :=
  ⟨_, _, _, single, fun k => [some k], fun _ => keys, deferred⟩

/-- Counts are in parent order i, d, e, independent of diagnostic IDs. -/
def edges : List (Edge Nat) :=
  [parent false [0, 1, 3], parent true [0, 2], parent true [0, 1, 2]]

def counts (k : Nat) : List Nat := edges.map (·.count k)

def origin : Connection Nat :=
  { enabled := true, current := { db := 0 }, tx := some { origin := 0, outerName := none } }

def before : Connection Nat :=
  { origin with current := ⟨1, { declared := 1 }⟩ }

theorem seeded : origin.statement 1 (changes edges 0 1) = some before := rfl

def attempt (k : Nat) : Option (Connection Nat) :=
  before.statement k (changes edges 1 k)

theorem gate (k : Nat) : (attempt k).isSome = true ↔ Valid (immediateEdges edges) k :=
  statement_iff_immediate_valid edges (s := before) rfl rfl rfl ⟨rfl, rfl⟩
    ((total_zero_iff _ _).mp rfl) rfl

theorem equal_total_refused :
    counts 1 = [0, 1, 0] ∧ counts 2 = [1, 0, 0] ∧
      total edges 1 = total edges 2 ∧ (attempt 2).isSome = false := by decide +kernel

theorem deferred_growth :
    counts 3 = [0, 1, 1] ∧
      (attempt 3).map (fun t => (t.current.counters.pending, t.commit.isSome)) =
        some (2, false) := by decide +kernel

theorem repaired : (attempt 0).map (fun t => (t.current.counters.pending, t.commit.isSome)) =
    some (0, true) := by decide +kernel

/-- Aggregate tracking alone cannot locate an initial violation. A zero
change can pass the gate while an immediate edge remains unsatisfied. -/
def dirty : Connection Nat := { before with current := { before.current with db := 2 } }

theorem initial_immediate_needed :
    Tracks edges dirty.current.counters dirty.current.db ∧
      (dirty.statement 2 (changes edges 2 2)).isSome = true ∧
      ¬Valid (immediateEdges edges) 2 := by
  rw [← total_zero_iff]
  exact ⟨⟨rfl, rfl⟩, rfl, by decide +kernel⟩

end Silmaril.SQLite.Relational.ForeignKey.Examples.ThreeEdges
