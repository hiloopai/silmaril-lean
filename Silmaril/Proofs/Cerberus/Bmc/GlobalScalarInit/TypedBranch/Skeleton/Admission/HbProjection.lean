module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection.Defs
import Silmaril.Cerberus.Bmc.Cat.GuardedRecurrence.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection

open Cat (Matrix vertices)

private theorem recurrence (r : Readouts) (ok : r.checkRecurrence = true) :
    r.hb.GuardedRecurrence r.step r.active := by
  have mem (v : Fin Branch.Rows) : v ∈ vertices Branch.Rows :=
    List.mem_ofFn.mpr ⟨v, rfl⟩
  intro b hb a ha
  have bits := List.all_eq_true.mp (List.all_eq_true.mp ok a (mem a)) b (mem b)
  have eq : r.hb a b = (r.step a b || (vertices Branch.Rows).any
      (fun k => r.active k && r.step a k && r.hb k b)) := by
    simpa [ha, hb] using bits
  change r.hb a b = true ↔ r.step a b = true ∨ ∃ k, r.active k = true ∧ r.step a k = true ∧ r.hb k b = true
  rw [eq]
  simp [List.any_eq_true, mem, Bool.or_eq_true, Bool.and_eq_true, and_assoc]

theorem closureProof (r : Readouts) (rank : Fin Branch.Rows → Fin Branch.Rows)
    (eqs : r.checkRecurrence = true) (ranked : r.step.checkStrictRank r.active rank = true)
    (a b : Fin Branch.Rows) (ha : r.active a = true) (hb : r.active b = true) :
    r.hb.Holds a b ↔ (r.step.guard r.active).plus.Holds a b :=
  Matrix.guardedRecurrence_iff_plus (recurrence r eqs) ranked a b ha hb

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.HbProjection
