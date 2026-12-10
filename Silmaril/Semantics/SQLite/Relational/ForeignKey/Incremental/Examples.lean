module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Incremental.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Examples

/-! Incremental events for a deferred statement and a repairing statement. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey.Examples

open Silmaril.Relational.ForeignKey (Plan Edit Exclusive)

def orphans : Rows := ([some 7, some 7, none], [])
def repaired : Rows := (orphans.1, [7])

def additions : Edit single ([], []) orphans :=
  .seq (.child [] [] none) (.seq (.child [none] [] (some 7)) (.child [some 7, none] [] (some 7)))

def repair : Edit single orphans repaired :=
  .parent orphans.1 [] 7 (by simp [Exclusive])

theorem two_orphans : additions.delta = 2 := by decide
theorem repair_duplicates : repair.delta = -2 := by decide
theorem deletion_loses_both : repair.reverse.delta = 2 := by decide

def addPlan : Plan ([], []) orphans [singleEdge true] := .cons _ additions .nil

def repairPlan : Plan orphans repaired [singleEdge true] := .cons _ repair .nil

def incrementalRepair : Option Rows := do
  let initial : Connection Rows := { enabled := true, current := { db := ([], []) } }
  let s ← initial.beginTx
  let t ← s.statement orphans addPlan.events
  guard t.commit.isNone
  let u ← t.statement repaired repairPlan.events
  return (← u.commit).current.db

theorem commit_after_repair : incrementalRepair = some repaired := by decide

/-- The scan premise fails if the old parent remains a witness. -/
theorem duplicate_parent_not_exclusive : ¬ Exclusive single [some 7] [7] 7 := by
  intro h
  have impossible := h (some 7) (by simp) rfl 7 (by simp)
  exact Bool.noConfusion impossible

end Silmaril.SQLite.Relational.ForeignKey.Examples
