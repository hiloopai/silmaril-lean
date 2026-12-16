module

public import Silmaril.Prelude.PointerMeta.Defs
import Init.Data.List.Nat.Pairwise

/-! # Exact membership, order and summary laws -/

public section
namespace Silmaril.PointerMeta

@[simp] theorem Info.hasPointer_iff (x : Info) :
    x.hasPointer = true ↔ x = .direct ∨ x = .indirect := by cases x <;> decide

theorem Info.free_iff (x : Info) :
    x = .free ↔ ¬(x = .direct ∨ x = .indirect) ∧ x ≠ .unknown := by cases x <;> decide

theorem Info.Refines.eq_of_known {base field : Info} (h : base.Refines field)
    (known : base ≠ .unknown) : field = base := h.resolve_left known

theorem Info.array_free_iff (x : Info) (n : Nat) :
    x.array n = .free ↔ n = 0 ∨ x = .free := by
  cases n <;> cases x <;> simp [Info.array, Info.nested]

theorem Info.array_indirect_iff (x : Info) (n : Nat) :
    x.array n = .indirect ↔ n ≠ 0 ∧ x.hasPointer := by
  cases n <;> cases x <;> simp [Info.array, Info.nested]

namespace Fields
variable {n : Nat} (fs : Fields n) (p : Info → Bool) (i : Fin n)

@[simp] theorem mem_indices : i ∈ fs.indices p ↔ p (fs.info i) := by
  simp [indices, List.mem_finRange]

theorem indices_ordered : (fs.indices p).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

theorem indices_nodup : (fs.indices p).Nodup := (fs.indices_ordered p).imp Fin.ne_of_lt

@[simp] theorem mem_direct : i ∈ fs.direct ↔ fs.info i = .direct := by simp [direct]
@[simp] theorem mem_indirect : i ∈ fs.indirect ↔ fs.info i = .indirect := by simp [indirect]
@[simp] theorem mem_unknown : i ∈ fs.unknown ↔ fs.info i = .unknown := by simp [unknown]
@[simp] theorem mem_either : i ∈ fs.either ↔ fs.info i = .direct ∨ fs.info i = .indirect := by
  simp [either]

theorem either_iff : i ∈ fs.either ↔ i ∈ fs.direct ∨ i ∈ fs.indirect := by simp

theorem direct_not_indirect (h : i ∈ fs.direct) : i ∉ fs.indirect := by
  simp [(fs.mem_direct i).mp h]

theorem summary_indirect_iff : fs.summary = .indirect ↔ ∃ j, j ∈ fs.either := by
  simp [summary, List.mem_ofFn, either]
  grind

theorem summary_free_iff : fs.summary = .free ↔ ∀ j, fs.info j = .free := by
  unfold summary; dsimp only
  split <;> simp_all [List.any_eq_true, List.mem_ofFn]
  grind

theorem summary_free_iff_empty :
    fs.summary = .free ↔ fs.either = [] ∧ fs.unknown = [] := by
  rw [summary_free_iff]
  simp only [List.eq_nil_iff_forall_not_mem, mem_either, mem_unknown, Info.free_iff, forall_and]

theorem summary_ne_direct : fs.summary ≠ .direct := by
  unfold summary; dsimp only; split <;> simp_all; split <;> decide

theorem summary_unknown_iff :
    fs.summary = .unknown ↔ fs.either = [] ∧ fs.unknown ≠ [] := by
  have h := fs.summary_indirect_iff
  have e := List.eq_nil_iff_forall_not_mem (l := fs.either)
  cases hs : fs.summary <;> grind [summary_ne_direct, summary_free_iff_empty]

end Fields
end Silmaril.PointerMeta
