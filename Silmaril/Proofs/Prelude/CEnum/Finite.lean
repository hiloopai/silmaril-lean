module

public import Silmaril.Prelude.CEnum.Finite.Defs

/-! Finite search and the canonical ordering of a duplicate-free integer list. -/

public section
namespace Silmaril.Proofs.CEnum

theorem sorted {xs : List Int} (hx : xs.Nodup) :
    (xs.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· < ·) := by
  have le := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
    (by simp; omega) (by simp; omega) xs
  have ne := (List.mergeSort_perm xs (fun a b => decide (a ≤ b))).symm.nodup hx
  exact (List.pairwise_and_iff.mpr ⟨le, ne⟩).imp (by simp; omega)

theorem unique {xs ys : List Int} (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (same : ∀ c, c ∈ xs ↔ c ∈ ys) : xs = ys := by
  have nx : xs.Nodup := hx.imp fun h => Int.ne_of_lt h
  have ny : ys.Nodup := hy.imp fun h => Int.ne_of_lt h
  exact List.Perm.eq_of_pairwise (by intros; omega) hx hy
    ((List.perm_ext_iff_of_nodup nx ny).mpr same)

theorem find_index {n : Nat} (f : Fin n → Int) (inj : Function.Injective f) (c : Int) (i : Fin n) :
    (List.finRange n).find? (fun j => decide (f j = c)) = some i ↔ f i = c := by
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun j => decide (f j = c)) h)
  · intro hi
    have found : ((List.finRange n).find? (fun j => decide (f j = c))).isSome :=
      List.find?_isSome.mpr ⟨i, List.mem_finRange i, decide_eq_true hi⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp found
    have eq := of_decide_eq_true (List.find?_some (p := fun j => decide (f j = c)) hj)
    exact hj.trans (congrArg some (inj (eq.trans hi.symm)))

end Silmaril.Proofs.CEnum
