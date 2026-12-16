module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Occurrence.Queue.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.CommonQueue

theorem assemblyProof {α : Type} {mode : Bool} {rows : List Row} {aid slot : Nat} {row : Row}
    (memPrefix : List α) (blocks : List (List α)) (rval : Row → α) (suffix : List α)
    (counts : blocks.map List.length = beforeRvalCounts mode rows)
    (find : (reads rows).find? (·.id == aid) = some row)
    (atSlot : rvalSlot mode rows aid = some slot) :
    (assemble memPrefix blocks rows rval suffix)[memPrefix.length + slot]? = some (rval row) := by
  unfold rvalSlot at atSlot
  cases h : (reads rows).findIdx? (·.id == aid) with
  | none => simp [h] at atSlot
  | some rank =>
    simp only [h, Option.map_some, Option.some.injEq] at atSlot
    rw [List.find?_eq_bind_findIdx?_getElem?, h] at find
    change (reads rows)[rank]? = some row at find
    have size : (memPrefix ++ blocks.flatten).length = memPrefix.length + (beforeRvalCounts mode rows).sum := by
      simp [counts]
    have nth : ((reads rows).map rval)[rank]? = some (rval row) := by simp [List.getElem?_map, find]
    have bound := (List.getElem?_eq_some_iff.mp nth).choose
    rw [← atSlot, ← Nat.add_assoc, ← size]
    simp only [assemble, List.append_assoc]
    rw [← List.append_assoc memPrefix, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left bound, nth]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.CommonQueue
