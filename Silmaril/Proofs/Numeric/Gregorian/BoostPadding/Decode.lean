module

public import Silmaril.Numeric.Gregorian.BoostPadding.Defs
import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms

/-! Refinement of the two March-aligned forward paths. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.BoostPadding

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.BoostPadding
open Silmaril.Numeric.Gregorian.BoostPadding.Internal
open Silmaril.Numeric.Gregorian.DateConversionReferences

theorem paddedQuarter_eq (a : Int) : paddedQuarterDay a = 4 * paddedDay a + 3 := by
  simp only [paddedQuarterDay, paddedDay]
  omega

theorem decode1_eq (day : Int) : decode1 day = CivilDate.ofEpochDay day := by
  rw [← Boost.decode_exact]
  let a := aligned day
  let b := (4 * a + 3) / 146097
  let c := a - (146097 * b) / 4
  let y := (4 * c + 3) / 1461
  have ac : day + Boost.unixJulianDay + 32044 = a := by dsimp [Boost.unixJulianDay, a, aligned]; omega
  have pad : paddedDay a = c + 36525 * b := by dsimp only [paddedDay, c]; omega
  have year : (4 * paddedDay a + 3) / 1461 = y + 100 * b := by rw [pad]; dsimp only [y]; omega
  have ordinal : paddedDay a - (1461 * (y + 100 * b)) / 4 = c - (1461 * y) / 4 := by
    rw [pad]
    omega
  simp only [decode1, Boost.decode, ac]
  change fields ((4 * paddedDay a + 3) / 1461)
    (paddedDay a - (1461 * ((4 * paddedDay a + 3) / 1461)) / 4) =
      fields (100 * b + y) (c - (1461 * y) / 4)
  rw [year, ordinal, Int.add_comm y]

theorem decode2_eq (day : Int) : decode2 day = CivilDate.ofEpochDay day := by
  rw [← decode1_eq]
  simp only [decode2, decode1, paddedQuarter_eq]
  congr 1
  omega

theorem dayRange_iff (day : Int) :
    DayRange day ↔ 0 ≤ aligned day ∧ paddedQuarterDay (aligned day) < 4294967296 := by
  rw [paddedQuarter_eq]
  let a := aligned day
  have compare : paddedDay a ≤ 1073741823 ↔ a ≤ 1073719775 := by
    let b := (4 * a + 3) / 146097
    change a + b - b / 4 ≤ _ ↔ _
    constructor
    · intro h
      apply Int.le_of_not_gt
      intro ha
      have hb : 29397 ≤ b := by dsimp only [b]; omega
      omega
    · intro ha
      have hb : b ≤ 29397 := by dsimp only [b]; omega
      omega
  have bounds : DayRange day ↔ 0 ≤ a ∧ a ≤ 1073719775 := by
    simp only [DayRange, a, aligned]
    omega
  change DayRange day ↔ 0 ≤ a ∧ 4 * paddedDay a + 3 < 4294967296
  rw [bounds, ← compare]
  omega

private theorem u32_eq {x : Int} (lo : 0 ≤ x) (hi : x < 4294967296) : u32 x = x :=
  Int.emod_eq_of_lt lo hi

private theorem clearLowTwo_eq {x : Int} (lo : 0 ≤ x) (hi : x < 4294967296) :
    clearLowTwo x = 4 * (x / 4) := by
  let n := x.toNat
  have nx : (n : Int) = x := Int.toNat_of_nonneg lo
  have hn : n < 4294967296 := by omega
  have upper : (n &&& 4294967292) / 4 = n / 4 := by
    rw [show (4 : Nat) = 2^2 by decide, Nat.and_div_two_pow]
    change n / 4 &&& (2^30 - 1) = n / 4
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have lower : (n &&& 4294967292) % 4 = 0 := by
    rw [show (4 : Nat) = 2^2 by decide, Nat.and_mod_two_pow]
    change (n % 4 &&& 0) = 0
    simp
  have mask : n &&& 4294967292 = 4 * (n / 4) := by omega
  change ((n &&& 4294967292 : Nat) : Int) = _
  rw [mask, Int.natCast_mul, Int.natCast_ediv, nx]
  rfl

private theorem wordFields_eq {y e : Int} (hy : 0 ≤ y ∧ y ≤ 3000000)
    (he : 0 ≤ e ∧ e ≤ 365) : wordFields y e = fields y e := by
  let m := (5 * e + 2) / 153
  have hm : 0 ≤ m ∧ m ≤ 11 := by dsimp only [m]; omega
  simp only [wordFields, fields, u32_eq (x := 5 * e + 2) (by omega) (by omega)]
  change CivilDate.mk _ _ _ = CivilDate.mk _ _ _
  rw [u32_eq (x := 153 * m + 2) (by omega) (by omega),
    u32_eq (x := m + 3 - 12 * (m / 10)) (by omega) (by omega),
    u32_eq (x := e - (153 * m + 2) / 5 + 1) (by dsimp only [m]; omega) (by omega)]
  unfold signed32
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem forwardBounds {day : Int} (range : DayRange day) :
    let a := aligned day
    let b := (4 * a + 3) / 146097
    let p := paddedDay a
    0 ≤ a ∧ a < 2147483648 ∧ 0 ≤ 4 * a + 3 ∧ 4 * a + 3 < 4294967296 ∧
    0 ≤ b ∧ b ≤ 29397 ∧ 0 ≤ p ∧ 4 * p + 3 < 4294967296 := by
  have hlo := range.1
  have hhi := range.2
  let a := aligned day
  let b := (4 * a + 3) / 146097
  have ha : 0 ≤ a ∧ a ≤ 1073719775 := by dsimp only [a, aligned]; omega
  have hb : 0 ≤ b ∧ b ≤ 29397 := by dsimp only [b]; omega
  have hp : 0 ≤ paddedDay a := by change 0 ≤ a + b - b / 4; omega
  have hq := ((dayRange_iff day).mp range).2
  rw [paddedQuarter_eq] at hq
  exact ⟨ha.1, by omega, by omega, by omega, hb.1, hb.2, hp, hq⟩

theorem decodeWord1_eq (day : Int32) (range : DayRange day.toInt) :
    decodeWord1 day = some (decode1 day.toInt) := by
  let a := aligned day.toInt
  let b := (4 * a + 3) / 146097
  let p := paddedDay a
  let y := (4 * p + 3) / 1461
  let e := p - (1461 * y) / 4
  obtain ⟨ha, hsum, hq0, hq, _, _, hp, hpad⟩ := forwardBounds range
  change 0 ≤ a at ha
  change a < 2147483648 at hsum
  change 0 ≤ p at hp
  change 4 * p + 3 < 4294967296 at hpad
  have hy : 0 ≤ y ∧ y ≤ 3000000 := by dsimp only [y]; omega
  have product : 0 ≤ 1461 * y ∧ 1461 * y < 4294967296 := by dsimp only [y]; omega
  have he : 0 ≤ e ∧ e ≤ 365 := by dsimp only [e, y]; omega
  unfold decodeWord1 decode1
  change (if a < 2147483648 then _ else none) = _
  rw [ite_eq_left hsum]
  dsimp only
  rw [show u32 (day.toInt + 2472632) = a from u32_eq (x := a) ha (by omega),
    u32_eq (x := 4 * a + 3) hq0 hq,
    show u32 (a + b - b / 4) = p from u32_eq hp (by omega),
    u32_eq (x := 4 * p + 3) (by omega) hpad,
    u32_eq (x := 1461 * y) product.1 product.2,
    u32_eq (x := e) he.1 (by omega), wordFields_eq hy he]

theorem decodeWord2_eq (day : Int32) (range : DayRange day.toInt) :
    decodeWord2 day = some (decode2 day.toInt) := by
  let a := aligned day.toInt
  let q := 4 * a + 3
  let b := q / 146097
  let p := paddedQuarterDay a
  let y := p / 1461
  let r := p - 1461 * y
  obtain ⟨ha, hsum, hq0, hq, hb0, hb, hp, hpad⟩ := forwardBounds range
  change 0 ≤ a at ha
  change a < 2147483648 at hsum
  have pFit : 0 ≤ p ∧ p < 4294967296 := by
    dsimp only [p]
    rw [paddedQuarter_eq]
    exact ⟨by change 0 ≤ paddedDay a at hp; omega, hpad⟩
  have hy : 0 ≤ y ∧ y ≤ 3000000 := by dsimp only [y]; omega
  have product : 0 ≤ 1461 * y ∧ 1461 * y < 4294967296 := by dsimp only [y]; omega
  have hr : 0 ≤ r ∧ r ≤ 1460 := by dsimp only [r, y]; omega
  have he : 0 ≤ r / 4 ∧ r / 4 ≤ 365 := by omega
  have align : day.toInt + 32044 + 2440588 = a := by dsimp only [a, aligned]; omega
  simp only [decodeWord2, align, ite_eq_left hsum]
  rw [u32_eq (x := a) ha (by omega), u32_eq (x := q) hq0 hq,
    clearLowTwo_eq (x := b) hb0 (by omega),
    show u32 (q + (4 * b - 4 * (b / 4))) = p from u32_eq pFit.1 pFit.2,
    u32_eq (x := 1461 * y) product.1 product.2,
    u32_eq (x := r) hr.1 (by omega), wordFields_eq hy he]
  rfl

theorem decodeWords_overflow_iff (day : Int32) :
    (decodeWord1 day = none ↔ 2145011015 < day.toInt) ∧
    (decodeWord2 day = none ↔ 2145011015 < day.toInt) := by
  have guard1 : day.toInt + 2472632 < 2147483648 ↔ day.toInt ≤ 2145011015 := by omega
  have guard2 : day.toInt + 32044 + 2440588 < 2147483648 ↔ day.toInt ≤ 2145011015 := by omega
  by_cases h : day.toInt ≤ 2145011015
  · simp [decodeWord1, decodeWord2, guard1, guard2, h, show ¬ 2145011015 < day.toInt by omega]
  · simp [decodeWord1, decodeWord2, guard1, guard2, h, show 2145011015 < day.toInt by omega]

end Silmaril.Proofs.Numeric.Gregorian.BoostPadding
