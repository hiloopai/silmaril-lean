module

public import Silmaril.Numeric.Superaccumulator.Chunked.Defs

/-! Local radix arithmetic, canonical representation and checked ripple carries. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Chunked

open Silmaril.Numeric.Superaccumulator.Chunked

variable {w n : Nat}

theorem base_pos (w : Nat) : 0 < base w := Int.pow_pos (by decide)

private theorem base_ne (w : Nat) : base w ≠ 0 := by
  have := base_pos w
  omega

private theorem low_range (x : BitVec w) : 0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) < base w := by
  have h := x.isLt
  unfold base
  have hp : ((2 ^ w : Nat) : Int) = 2 ^ w := Int.natCast_pow 2 w
  omega

private theorem low_ofInt (t : Int) : ((BitVec.ofInt w t).toNat : Int) = t % base w := by
  rw [BitVec.toNat_ofInt, Int.natCast_pow]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (base_ne w))

theorem carry_spec (w : Nat) (t : Int) :
    (BitVec.ofInt w t).toNat + base w * (t / base w) = t := by
  rw [low_ofInt, Int.emod_add_mul_ediv]

theorem carry_bound (a b : BitVec w) (c : Int) (hc : 0 ≤ c ∧ c ≤ 1) :
    let t := (a.toNat : Int) + b.toNat + c
    0 ≤ t ∧ t < 2 * base w ∧ 0 ≤ t / base w ∧ t / base w ≤ 1 := by
  have := low_range a
  have := low_range b
  have h := base_pos w
  dsimp
  refine ⟨by omega, by omega, (Int.le_ediv_iff_mul_le h).2 (by omega), ?_⟩
  have hd : ((a.toNat : Int) + b.toNat + c) / base w < 2 :=
    (Int.ediv_lt_iff_lt_mul h).2 (by omega)
  omega

theorem insert_carry_bound (a : BitVec w) (z : Int) :
    let t := a.toNat + z % base w
    0 ≤ t ∧ t < 2 * base w ∧ 0 ≤ t / base w ∧ t / base w ≤ 1 := by
  simpa only [low_ofInt, Int.add_zero] using carry_bound a (BitVec.ofInt w z) 0 (by decide)

private theorem base_eq_twice (hw : 0 < w) : base w = 2 ^ (w - 1) * 2 := by
  unfold base
  rw [← Int.pow_succ, show (w - 1).succ = w by omega]

theorem top_merge_bound (hw : 0 < w) (a b : BitVec w) (c : Int) (hc : 0 ≤ c ∧ c ≤ 1) :
    let t := a.toInt + b.toInt + c
    (-base w) ≤ t ∧ t < base w := by
  have := base_eq_twice hw
  have := BitVec.le_toInt a
  have := BitVec.toInt_lt (x := a)
  have := BitVec.le_toInt b
  have := BitVec.toInt_lt (x := b)
  dsimp
  omega

private theorem limit_succ (w n : Nat) : limit w (n + 1) = limit w n * base w := by
  unfold limit base
  rw [Nat.mul_succ, Nat.add_right_comm, Int.pow_add]

theorem insert_step_bound (a : BitVec w) (z : Int)
    (hz : -limit w (n + 1) ≤ z ∧ z ≤ limit w (n + 1)) :
    let next := z / base w + (a.toNat + z % base w) / base w
    (-limit w n) ≤ next ∧ next ≤ limit w n := by
  have hq : (a.toNat + z) / base w = z / base w + (a.toNat + z % base w) / base w := by
    conv => lhs; rw [← Int.emod_add_mul_ediv z (base w), ← Int.add_assoc]
    rw [Int.add_mul_ediv_left _ _ (base_ne w), Int.add_comm]
  have := low_range a
  rw [limit_succ] at hz
  dsimp
  rw [← hq]
  constructor
  · rw [Int.le_ediv_iff_mul_le (base_pos w), Int.neg_mul]
    omega
  · have h : (a.toNat + z) / base w < limit w n + 1 := by
      rw [Int.ediv_lt_iff_lt_mul (base_pos w), Int.add_mul, Int.one_mul]
      omega
    omega

theorem top_insert_bound (hw : 0 < w) (a : BitVec w) (z : Int)
    (hz : -limit w 0 ≤ z ∧ z ≤ limit w 0) :
    -base w ≤ a.toInt + z ∧ a.toInt + z < base w := by
  simp only [limit, Nat.mul_zero, Nat.zero_add] at hz
  have := base_eq_twice hw
  have := BitVec.le_toInt a
  have := BitVec.toInt_lt (x := a)
  omega

private theorem fits_div (z : Int) : Fits w (n + 1) z ↔ Fits w n (z / base w) := by
  unfold Fits
  rw [limit_succ, Int.le_ediv_iff_mul_le (base_pos w),
    Int.ediv_lt_iff_lt_mul (base_pos w), Int.neg_mul]

private theorem cons_div (a : BitVec w) (hi : Int) :
    (a.toNat + base w * hi) / base w = hi := by
  rw [Int.add_mul_ediv_left _ _ (base_ne w),
    Int.ediv_eq_zero_of_lt (low_range a).1 (low_range a).2, Int.zero_add]

private theorem cons_mod (a : BitVec w) (hi : Int) :
    (a.toNat + base w * hi) % base w = a.toNat := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (low_range a).1 (low_range a).2]

theorem value_fits (x : State w n) : Fits w n (value x) := by
  induction x with
  | top a => simpa [Fits, limit, value] using And.intro (BitVec.le_toInt a) (BitVec.toInt_lt (x := a))
  | cons a x ih => simpa only [value, fits_div, cons_div] using ih

theorem value_zero (w n : Nat) : value (zero w n) = 0 := by
  induction n <;> simp [zero, value, *]

theorem negative_spec (x : State w n) : negative x = true ↔ value x < 0 := by
  induction x with
  | top a => simp [negative, value, BitVec.msb_eq_toInt]
  | cons a x ih =>
    rw [negative, ih, value, ← cons_div a (value x), Int.ediv_lt_iff_lt_mul (base_pos w)]
    simp [cons_div]

theorem value_inj {x y : State w n} (h : value x = value y) : x = y := by
  induction x with
  | top a =>
    cases y with
    | top b => exact congrArg State.top (BitVec.eq_of_toInt_eq h)
  | cons a x ih =>
    cases y with
    | cons b y =>
      have hq := congrArg (· / base w) h
      have hr := congrArg (· % base w) h
      simp only [value, cons_div] at hq
      simp only [value, cons_mod] at hr
      rw [BitVec.eq_of_toNat_eq (show a.toNat = b.toNat by omega), ih hq]

private theorem top_spec (hw : 0 < w) (z : Int) :
    (top? w z).map value = if Fits w 0 z then some z else none := by
  by_cases h : Fits w 0 z
  · have hz : -2 ^ (w - 1) ≤ z ∧ z < 2 ^ (w - 1) := by simpa [Fits, limit] using h
    simp only [top?, BitVec.toInt_ofInt_eq_self hw hz.1 hz.2, h, ↓reduceIte, Option.map_some, value]
  · have hn : (BitVec.ofInt w z).toInt ≠ z := by
      intro he
      apply h
      rw [← he]
      exact value_fits (.top (BitVec.ofInt w z))
    simp only [top?, hn, h, ↓reduceIte, Option.map_none]

/-- Reattaching a normalized digit preserves success and failure of the high-word check. -/
private theorem cons_spec (lo : BitVec w) {r : Option (State w n)} {hi z : Int}
    (hr : r.map value = if Fits w n hi then some hi else none)
    (hz : lo.toNat + base w * hi = z) :
    (r.map (.cons lo)).map value = if Fits w (n + 1) z then some z else none := by
  subst z
  simp only [fits_div, cons_div]
  by_cases h : Fits w n hi <;> simp only [h, ↓reduceIte] at hr ⊢
  · obtain ⟨s, rfl, rfl⟩ := Option.map_eq_some_iff.mp hr
    rfl
  · cases r <;> simp_all

theorem insert_spec (hw : 0 < w) (x : State w n) (z : Int) :
    (insert? x z).map value =
      if Fits w n (value x + z) then some (value x + z) else none := by
  induction x generalizing z with
  | top hi => exact top_spec hw _
  | cons lo rest ih =>
    by_cases h : z = 0
    · simp only [insert?, h, ↓reduceIte, Option.map_some, Int.add_zero, value_fits]
    · simp only [insert?, h, ↓reduceIte, value]
      apply cons_spec _ (ih _)
      have ht := carry_spec w (lo.toNat + z % base w)
      have hz := Int.emod_add_mul_ediv z (base w)
      rw [Int.mul_add, Int.mul_add]
      omega

theorem mergeCarry_spec (hw : 0 < w) (x y : State w n) (c : Int) :
    (mergeCarry? x y c).map value =
      if Fits w n (value x + value y + c) then some (value x + value y + c) else none := by
  induction x generalizing c with
  | top a =>
    cases y with
    | top b => exact top_spec hw _
  | cons a x ih =>
    cases y with
    | cons b y =>
      simp only [mergeCarry?, value]
      apply cons_spec _ (ih _ _)
      have ht := carry_spec w ((a.toNat : Int) + b.toNat + c)
      rw [Int.mul_add, Int.mul_add]
      omega

theorem merge_spec (hw : 0 < w) (x y : State w n) :
    (merge? x y).map value =
      if Fits w n (value x + value y) then some (value x + value y) else none := by
  simpa only [merge?, Int.add_zero] using mergeCarry_spec hw x y 0

theorem representable_iff (hw : 0 < w) (z : Int) :
    (∃ x : State w n, value x = z) ↔ Fits w n z := by
  constructor
  · rintro ⟨x, rfl⟩
    exact value_fits x
  · intro h
    have hz := insert_spec hw (zero w n) z
    simp only [value_zero, Int.zero_add, h, ↓reduceIte] at hz
    obtain ⟨x, _, hx⟩ := Option.map_eq_some_iff.mp hz
    exact ⟨x, hx⟩

theorem merge_comm (hw : 0 < w) (x y : State w n) : merge? x y = merge? y x := by
  have h : (merge? x y).map value = (merge? y x).map value := by
    rw [merge_spec hw, merge_spec hw, Int.add_comm (value y)]
  cases ha : merge? x y <;> cases hb : merge? y x <;> simp [ha, hb] at h ⊢
  exact value_inj h

end Silmaril.Proofs.Numeric.Superaccumulator.Chunked
