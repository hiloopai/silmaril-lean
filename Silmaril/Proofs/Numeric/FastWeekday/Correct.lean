module

public import Silmaril.Numeric.FastWeekday.Defs

public section

namespace Silmaril.Proofs.Numeric.FastWeekday

open Silmaril.Numeric
open Silmaril.Numeric.FastWeekday

theorem code_toISO (encoding : Encoding) (day : DayIndex) :
    encoding.toISO? (encoding.code day) = some (DayIndex.weekday day) := by
  unfold DayIndex at day
  cases encoding
  · simp only [Encoding.toISO?, Encoding.code, Encoding.epochShift, Encoding.firstCode,
      DayIndex.weekday, Int.add_zero]
    change (if 0 ≤ (day + 4) % 7 ∧ (day + 4) % 7 ≤ 6 then
        some (if (day + 4) % 7 = 0 then 7 else (day + 4) % 7) else none) =
      some ((day + 3) % 7 + 1)
    rw [ite_eq_left (show 0 ≤ (day + 4) % 7 ∧ (day + 4) % 7 ≤ 6 by omega)]
    split <;> congr 1 <;> omega
  · change (if 1 ≤ (day + 3) % 7 + 1 ∧ (day + 3) % 7 + 1 ≤ 7 then
        some ((day + 3) % 7 + 1) else none) = some ((day + 3) % 7 + 1)
    rw [ite_eq_left (show 1 ≤ (day + 3) % 7 + 1 ∧ (day + 3) % 7 + 1 ≤ 7 by omega)]

theorem simple_code (encoding : Encoding) (day : DayIndex) :
    simple encoding day = encoding.code day := by
  have hrem := Int.tmod_eq_emod (a := (day : Int)) (b := 7)
  have hlo := Int.lt_tmod_of_pos (day : Int) (b := 7) (by decide)
  cases encoding <;>
    simp only [simple, Encoding.code, Encoding.epochShift, Encoding.firstCode] <;>
    unfold DayIndex at * <;>
    rw [Int.tmod_eq_emod_of_nonneg (by omega)] <;>
    split at hrem <;> omega

theorem hinnant32_code (day : DayIndex) :
    hinnant32 day = Encoding.sundayZero.code day := by
  simp only [hinnant32, Encoding.code, Encoding.epochShift, Encoding.firstCode, Int.add_zero]
  unfold DayIndex at *
  split
  · exact Int.tmod_eq_emod_of_nonneg (by omega)
  · have hrem := Int.tmod_eq_emod (a := day + 5) (b := 7)
    split at hrem <;> omega

theorem neri32_code (day : DayIndex) (h : int32Range.Contains day) :
    neri32 day = Encoding.sundayZero.code day := by
  simp only [InputRange.Contains, int32Range] at h
  simp only [neri32, neriInput32, Encoding.code, Encoding.epochShift, Encoding.firstCode,
    Int.add_zero]
  unfold DayIndex at *
  split
  · rw [Int.emod_eq_of_lt (a := day + 4) (by omega) (by omega)]
  · rw [Int.add_zero, show day % 2^32 = day + 2^32 by omega]
    omega

theorem neri64_code (day : DayIndex) (h : int64Range.Contains day) :
    neri64 day = Encoding.sundayZero.code day := by
  simp only [InputRange.Contains, int64Range] at h
  simp only [neri64, Encoding.code, Encoding.epochShift, Encoding.firstCode, Int.add_zero]
  unfold DayIndex at *
  split
  · rw [Int.emod_eq_of_lt (a := day + 4) (by omega) (by omega)]
  · rw [show (day + -5) % 2^64 = day - 5 + 2^64 by omega]
    omega

theorem neri32Compiled_eq (day : DayIndex) :
    neri32Compiled day = neri32 day := by
  unfold neri32Compiled neri32
  let n := neriInput32 day
  have hn : 0 ≤ n ∧ n < 4294967296 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  let q := n / 7
  let estimate := n * 613566757 / 4294967296
  have he : q ≤ estimate ∧ estimate ≤ q + 1 := by
    dsimp [q, estimate]
    constructor <;> omega
  have hquot : ((n - estimate) / 2 + estimate) / 4 = q := by
    have havg : ((n - estimate) / 2 + estimate) / 4 = (n + estimate) / 8 := by omega
    dsimp [q] at *
    omega
  change n - ((n - estimate) / 2 + estimate) / 4 * 7 = n % 7
  rw [hquot]
  dsimp [q]
  omega

theorem topThree_eq_word (shift : Nat) (value : Int) :
    (BitVec.ofInt (3 + shift) value >>> shift).toNat = (topThree (2^shift) value).toNat := by
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow,
    topThree, Nat.pow_add, Int.natCast_mul, Int.natCast_pow]
  change (value % (8 * 2^shift)).toNat / 2^shift = (value % (8 * 2^shift) / 2^shift).toNat
  rw [← Int.toNat_natCast ((value % (8 * 2^shift)).toNat / 2^shift), Int.natCast_ediv,
    Int.natCast_pow, Int.toNat_of_nonneg (Int.emod_nonneg _ (by
      exact Int.ne_of_gt (Int.mul_pos (by decide) (Int.pow_pos (by decide)))))]
  rfl

/-- A biased word gives the desired code when its scaled error places the
    residue between the two edges of that code's bucket. -/
private theorem topThree_eq_code (encoding : Encoding) (day : DayIndex) (bucket value : Int)
    (hb : 0 < bucket)
    (lower : -bucket * encoding.code day ≤ 7 * value - 8 * bucket * (day + 4))
    (upper : 7 * value - 8 * bucket * (day + 4) < bucket * (7 - encoding.code day)) :
    topThree bucket value = encoding.code day := by
  let q := (day + encoding.epochShift) / 7
  let r := encoding.code day
  have hday : day + 4 = 7 * q + r := by
    cases encoding <;> simp only [q, r, Encoding.code, Encoding.epochShift, Encoding.firstCode] <;>
      unfold DayIndex at * <;> omega
  have hr : 0 ≤ r ∧ r < 8 := by
    cases encoding <;> simp only [r, Encoding.code, Encoding.epochShift, Encoding.firstCode] <;>
      unfold DayIndex at * <;> omega
  let residual := value - (8 * bucket) * q
  have hbase : 8 * bucket * (day + 4) = 7 * (8 * bucket * q) + 8 * (bucket * r) := by
    rw [hday, Int.mul_add]
    congr 1 <;> ac_rfl
  change -bucket * r ≤ _ at lower
  change _ < bucket * (7 - r) at upper
  rw [hbase, Int.neg_mul] at lower
  rw [hbase, Int.mul_sub, Int.mul_comm bucket 7] at upper
  have hres : bucket * r ≤ residual ∧ residual < bucket * (r + 1) := by
    dsimp only [residual]
    rw [Int.mul_add, Int.mul_one]
    omega
  have hlo := Int.mul_nonneg (Int.le_of_lt hb) hr.1
  have hhi := Int.mul_le_mul_of_nonneg_left (show r + 1 ≤ 8 by omega) (Int.le_of_lt hb)
  rw [Int.mul_comm bucket 8] at hhi
  have hmod : value % (8 * bucket) = residual := by
    rw [← Int.sub_mul_emod_self_left value (8 * bucket) q]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold topThree
  rw [hmod]
  apply Int.le_antisymm
  · have hh := (Int.ediv_lt_iff_lt_mul hb).2
      (show residual < (r + 1) * bucket by simpa only [Int.mul_comm] using hres.2)
    omega
  · exact Int.le_ediv_of_mul_le hb (by simpa only [Int.mul_comm] using hres.1)

private theorem wrapHigh32 (product : Int) :
    (product % 18446744073709551616) / 4294967296 =
      product / 4294967296 - 4294967296 * (product / 18446744073709551616) := by
  omega

theorem v3Unsigned_eq_signed (bias : Int) (day : DayIndex) :
    v3Unsigned bias day = v3Signed bias day := by
  let product : Int := day * 613566756
  change ((product % 18446744073709551616 % 4294967296 +
      4 * ((product % 18446744073709551616) / 4294967296) + bias) % 4294967296) / 536870912 =
    ((product % 4294967296 + 4 * (product / 4294967296) + bias) % 4294967296) / 536870912
  rw [wrapHigh32, Int.emod_emod_of_dvd _ (by decide : (4294967296 : Int) ∣ 18446744073709551616)]
  congr 1
  rw [← Int.sub_mul_emod_self_left
    (product % 4294967296 + 4 * (product / 4294967296) + bias) 4294967296
    (4 * (product / 18446744073709551616))]
  congr 1
  omega

private theorem v3Signed_eq_mulAdd (bias : Int) (day : DayIndex) :
    v3Signed bias day = mulAdd (2^29) 613566756 bias (4 * (day * 613566756 / 2^32)) day := by
  let product : Int := day * 613566756
  change ((product % 4294967296 + 4 * (product / 4294967296) + bias) % 4294967296) / 536870912 =
    ((613566756 * day + bias + 4 * (product / 4294967296)) % 4294967296) / 536870912
  congr 1
  rw [show product % 4294967296 + 4 * (product / 4294967296) + bias =
    product % 4294967296 + (4 * (product / 4294967296) + bias) by omega, Int.emod_add_emod]
  dsimp [product]
  rw [Int.mul_comm day 613566756]
  congr 1
  omega

theorem v2Arm_eq (day : DayIndex) :
    v2Arm day = Generated32.v2.run .sundayZero day := by
  let product : Int := day * -1840700268
  change ((613566757 * day + 2454267028 +
      (product % 18446744073709551616) / 4294967296) % 4294967296) / 536870912 =
    ((613566757 * day + 2454267028 + product / 4294967296) % 4294967296) / 536870912
  rw [wrapHigh32]
  congr 1
  rw [← Int.sub_mul_emod_self_left (613566757 * day + 2454267028 + product / 4294967296)
    4294967296 (product / 18446744073709551616)]
  congr 1
  unfold DayIndex at *
  omega

private theorem sevenResidues (day : Int) :
    day % 7 = 0 ∨ day % 7 = 1 ∨ day % 7 = 2 ∨ day % 7 = 3 ∨
      day % 7 = 4 ∨ day % 7 = 5 ∨ day % 7 = 6 := by omega

local macro "weekday_bounds" day:ident : tactic =>
  `(tactic|
    (simp only [Encoding.code, Encoding.epochShift, Encoding.firstCode, Int.add_zero]
     unfold DayIndex at *
     first
     | omega
     | rcases sevenResidues ($day + 4) with h | h | h | h | h | h | h <;>
         rw [h] <;> omega
     | rcases sevenResidues ($day + 3) with h | h | h | h | h | h | h <;>
         rw [h] <;> omega))

theorem generated32_code (variant : Generated32) (encoding : Encoding) (day : DayIndex)
    (h : (variant.inputRange encoding).Contains day) :
    variant.run encoding day = encoding.code day := by
  cases variant <;> cases encoding <;>
    simp only [Generated32.run, v2IsoMultiplier, reduceCtorEq, ite_true, ite_false,
      Generated32.inputRange, InputRange.Contains, int32Range] at h ⊢
  all_goals
    try rw [v3Unsigned_eq_signed, v3Signed_eq_mulAdd]
    unfold mulAdd
    apply topThree_eq_code _ _ _ _ (by decide)
    all_goals weekday_bounds day

theorem v3X86_code (day : DayIndex) (h : int32Range.Contains day) :
    v3X86 day = Encoding.sundayZero.code day := by
  simp only [InputRange.Contains, int32Range] at h
  rw [v3X86, v3Signed_eq_mulAdd]
  unfold mulAdd
  apply topThree_eq_code _ _ _ _ (by decide) <;> weekday_bounds day

theorem narrow64_code (encoding : Encoding) (day : DayIndex)
    (h : (narrow64Range encoding).Contains day) :
    narrow64 encoding day = encoding.code day := by
  cases encoding <;>
    simp only [narrow64, narrow64Range, InputRange.Contains, reduceCtorEq, ite_true, ite_false]
      at h ⊢ <;>
    unfold mulAdd <;>
    apply topThree_eq_code _ _ _ _ (by decide) <;> weekday_bounds day

theorem v1_64_code (encoding : Encoding) (day : DayIndex) (h : int64Range.Contains day) :
    v1_64 encoding day = encoding.code day := by
  cases encoding <;>
    simp only [v1_64, int64Range, InputRange.Contains, reduceCtorEq, ite_true, ite_false]
      at h ⊢ <;>
    unfold mulAdd <;>
    apply topThree_eq_code _ _ _ _ (by decide) <;> weekday_bounds day

theorem sparks_code (width : SparksWidth) (day : DayIndex) (h : width.inputRange.Contains day) :
    width.run day = Encoding.sundayZero.code day := by
  cases width <;>
    simp only [SparksWidth.inputRange, SparksWidth.run, InputRange.Contains, int16Range,
      int32Range, int64Range] at h ⊢ <;>
    unfold mulAdd <;>
    apply topThree_eq_code _ _ _ _ (by decide) <;> weekday_bounds day

theorem padding_mod (x divisor padding quotient : Int)
    (lower : 0 ≤ x - divisor * quotient) (upper : x - divisor * quotient < divisor + padding) :
    (x + padding * quotient) % (divisor + padding) = x - divisor * quotient := by
  rw [← Int.sub_mul_emod_self_left (x + padding * quotient) (divisor + padding) quotient,
    Int.add_mul, show x + padding * quotient - (divisor * quotient + padding * quotient) =
      x - divisor * quotient by omega]
  exact Int.emod_eq_of_lt lower upper

theorem firstAttempt_code (day : DayIndex) (h : int32Range.Contains day) :
    firstAttempt day = Encoding.sundayZero.code day := by
  simp only [InputRange.Contains, int32Range] at h
  simp only [firstAttempt, Encoding.code, Encoding.epochShift, Encoding.firstCode, Int.add_zero]
  unfold DayIndex at *
  let n := (day + if 0 ≤ day then 4 else 9 * 2^28) % 2^32
  change (n + n * 2454267027 / 17179869184) % 8 = (day + 4) % 7
  have hn : 0 ≤ n ∧ n ≤ 2415919103 ∧ n % 7 = (day + 4) % 7 := by
    dsimp only [n]
    split
    · rw [Int.emod_eq_of_lt (a := day + 4) (by omega) (by omega)]
      omega
    · rw [Int.emod_eq_of_lt (a := day + 9 * 2^28) (by omega) (by omega)]
      omega
  have hquot : n * 2454267027 / 17179869184 = n / 7 := by omega
  have hpad := padding_mod n 7 1 (n / 7) (by omega) (by omega)
  rw [hquot]
  simp only [Int.one_mul] at hpad
  change (n + n / 7) % 8 = n - 7 * (n / 7) at hpad
  rw [hpad]
  omega

theorem int32_in_int64 (day : DayIndex) (h : int32Range.Contains day) :
    int64Range.Contains day := by
  simp only [InputRange.Contains, int32Range, int64Range] at h ⊢
  unfold DayIndex at *
  omega

theorem int32_add_four_in_int32 (day : DayIndex) (h : int32AddFourRange.Contains day) :
    int32Range.Contains day := by
  simp only [InputRange.Contains, int32Range, int32AddFourRange] at h ⊢
  unfold DayIndex at *
  omega

theorem neri32Compiled_defined (day : DayIndex) (h : int32Range.Contains day) :
    int32Range.Contains (day + if 0 ≤ day then 4 else 0) ↔ int32AddFourRange.Contains day := by
  simp only [InputRange.Contains, int32Range, int32AddFourRange] at h ⊢
  unfold DayIndex at *
  split <;> omega

theorem hinnant32_defined (day : DayIndex) (h : int32Range.Contains day) :
    int32Range.Contains (day + if -4 ≤ day then 4 else 5) ↔ int32AddFourRange.Contains day := by
  simp only [InputRange.Contains, int32Range, int32AddFourRange] at h ⊢
  unfold DayIndex at *
  split <;> omega

end Silmaril.Proofs.Numeric.FastWeekday
