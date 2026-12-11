module

public import Silmaril.Numeric.Superaccumulator.Binned.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Map

/-! Local bounds apply at every intermediate node of a reduction. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Binned

open Silmaril.Numeric.Superaccumulator.Binned

theorem fits_product {l m p q : Nat} {x y : Term}
    (hx : x.Fits l p) (hy : y.Fits m q) : (x.product y).Fits (l + m) (p + q) := by
  refine ⟨Nat.add_le_add hx.1 hy.1, ?_⟩
  simp only [Term.product, Int.natAbs_mul, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2

theorem valid_merge {last p : Nat} {a b : Acc}
    (ha : Valid last p a) (hb : Valid last p b) : Valid last p (merge a b) := by
  intro i v h
  rw [lookup_merge] at h
  cases hx : a[i]? with
  | none => exact hb i v (by simpa [hx, combine] using h)
  | some x =>
    cases hy : b[i]? with
    | none => exact ha i v (by simpa [hx, hy, combine] using h)
    | some y =>
      simp only [hx, hy, combine, Option.some.injEq] at h
      subst v
      obtain ⟨hl, hc, hm⟩ := ha i x hx
      obtain ⟨_, _, hn⟩ := hb i y hy
      refine ⟨hl, by simp only [Bin.plus]; omega, ?_⟩
      simp only [Bin.plus, Nat.add_mul]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hm hn)

theorem valid_add {last p : Nat} {a : Acc} {t : Term}
    (ha : Valid last p a) (ht : t.Fits last p) : Valid last p (add a t) := by
  rw [← merge_empty a, ← merge_add]
  apply valid_merge ha
  intro i b h
  simp [add, lookup_deposit, combine] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hl, hm⟩ := ht
  simp only [Nat.one_mul]
  omega

theorem valid_reduce {last p : Nat} {ts : List Term}
    (h : ∀ t ∈ ts, t.Fits last p) : Valid last p (reduce ts) := by
  induction ts with
  | nil => simp [Valid, reduce]
  | cons t ts ih =>
    rw [reduce_cons]
    exact valid_add (ih (fun u hu => h u (.tail _ hu))) (h t (.head _))

theorem count_le_length {ts : List Term} {i : Nat} {b : Bin}
    (h : (reduce ts)[i]? = some b) : b.count ≤ ts.length := by
  rw [lookup_reduce] at h
  split at h
  · contradiction
  · cases h
    exact List.length_filter_le _ _

theorem size_reduce (ts : List Term) : (reduce ts).size ≤ ts.length := by
  induction ts with
  | nil => simp [reduce]
  | cons t ts ih =>
    rw [reduce_cons]
    exact Nat.le_trans Std.ExtTreeMap.size_alter_le_size (Nat.succ_le_succ ih)

theorem size_valid {last p : Nat} {a : Acc} (h : Valid last p a) : a.size ≤ last + 1 := by
  have sub : a.keys ⊆ List.range (last + 1) := by
    intro i hi
    rw [Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_isSome_getElem?,
      Option.isSome_iff_exists] at hi
    obtain ⟨b, hb⟩ := hi
    exact List.mem_range.mpr (Nat.lt_succ_of_le (h i b hb).1)
  simpa using a.nodup_keys.length_le_of_subset sub

theorem bin_width {last p g i : Nat} {a : Acc} {b : Bin}
    (h : Valid last p a) (hb : a[i]? = some b) (hc : b.count ≤ 2 ^ g) :
    b.coeff.natAbs < 2 ^ (p + g) := by
  obtain ⟨_, hn, hm⟩ := h i b hb
  have hp : 0 < 2 ^ p := Nat.pow_pos (by decide)
  calc
    b.coeff.natAbs ≤ b.count * (2 ^ p - 1) := hm
    _ < b.count * 2 ^ p := Nat.mul_lt_mul_of_pos_left (by omega) hn
    _ ≤ 2 ^ g * 2 ^ p := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (p + g) := by rw [Nat.pow_add, Nat.mul_comm]

theorem bin_roundtrip {last p g i : Nat} {a : Acc} {b : Bin}
    (h : Valid last p a) (hb : a[i]? = some b) (hc : b.count ≤ 2 ^ g) :
    (BitVec.ofInt (p + g + 1) b.coeff).toInt = b.coeff := by
  have hm := bin_width h hb hc
  have he : ((2 ^ (p + g) : Nat) : Int) = 2 ^ (p + g) := Int.natCast_pow _ _
  apply BitVec.toInt_ofInt_eq_self (by omega) <;> simp only [Nat.add_sub_cancel] <;> omega

end Silmaril.Proofs.Numeric.Superaccumulator.Binned
