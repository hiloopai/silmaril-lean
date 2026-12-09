module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1

variable {Addr : Type}

/-- In one typed valuation, the actual restored equality supplies both the
non-null tag and the provenance field used by the positive body item. -/
theorem positive_of_binding (c : Capture) (j : Join) (v : Nat → Pointer Addr)
    (a : Nat → Addr) (off : Pointer Addr → Int) (ok : check c j = true)
    (h : binding j v a) : positive j v off = true := by
  obtain ⟨hn, hp, hb⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  simp [binding] at h
  simp [positive, hn, hp, h, Pointer.isNull, Pointer.provenance, Int.not_le.mpr hb]

/-- Absent the binding, even an allocated pointer at the comparison bound
falsifies the VC. The address is held fixed; the provenance field changes. -/
theorem countermodel_without_binding (c : Capture) (j : Join) (a : Nat → Addr)
    (off : Pointer Addr → Int) (ok : check c j = true) :
    ∃ v : Nat → Pointer Addr, positive j v off = false ∧ ¬ binding j v a := by
  obtain ⟨_, _, hb⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  refine ⟨fun _ => .allocated j.bound (a j.address), ?_⟩
  simp [positive, Pointer.isNull, Pointer.provenance, binding, Int.ne_of_lt hb]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body1
