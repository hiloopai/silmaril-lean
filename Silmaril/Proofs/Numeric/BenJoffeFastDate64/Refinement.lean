module

public import Silmaril.Numeric.BenJoffeFastDate64.Words
import Silmaril.Proofs.Numeric.BenJoffeFastDate64.Correctness

public section

namespace Silmaril.Proofs.Numeric.BenJoffeFastDate64

open Silmaril.Numeric.Gregorian (CivilDate)
open Silmaril.Numeric.BenJoffeFastDate64

private def unsigned {w : Nat} (x : BitVec w) : Int := x.toNat

private theorem unsigned_ofInt (w : Nat) (x : Int) :
    unsigned (BitVec.ofInt w x) = x % 2 ^ w := by
  unfold unsigned
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _
    (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos w)))), Int.natCast_pow]
  rfl

private theorem unsigned_ofInt_eq {w : Nat} {x : Int} (lo : 0 ≤ x) (hi : x < 2 ^ w) :
    unsigned (BitVec.ofInt w x) = x := by
  rw [unsigned_ofInt, Int.emod_eq_of_lt lo hi]

private theorem word_of_unsigned {w : Nat} {word : BitVec w} {x : Int}
    (h : unsigned word = x) : word = BitVec.ofInt w x := by
  rw [← h]
  simp [unsigned]

private theorem ofInt_sub (w : Nat) (x y : Int) :
    BitVec.ofInt w (x - y) = BitVec.ofInt w x - BitVec.ofInt w y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem unsigned_wide (x y : BitVec 64) :
    unsigned (mulWide64 x y) = unsigned x * unsigned y := by
  have exactWidth : (x.setWidth 128).toNat * (y.setWidth 128).toNat < 2 ^ 128 := by
    rw [BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128),
      BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)]
    exact BitVec.toNat_mul_toNat_lt
  simp only [unsigned, mulWide64, BitVec.toNat_mul_of_lt exactWidth,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128), Int.natCast_mul]

private theorem unsigned_shift64 (word : BitVec 128) :
    unsigned (word >>> (64 : Nat)) = unsigned word / radix := by
  unfold unsigned
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Int.natCast_ediv]
  rfl

private theorem unsigned_high (word : BitVec 128) :
    unsigned (high64 word) = unsigned word / radix := by
  have h : (word >>> (64 : Nat)).toNat < 2 ^ 64 :=
    BitVec.toNat_ushiftRight_lt word 64 (by decide)
  have trunc : unsigned (high64 word) = unsigned (word >>> (64 : Nat)) := by
    unfold unsigned high64
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
  exact trunc.trans (unsigned_shift64 word)

private theorem unsigned_width {w : Nat} (v : Nat) (word : BitVec w) :
    unsigned (word.setWidth v) = unsigned word % 2 ^ v := by
  simp only [unsigned, BitVec.toNat_setWidth, Int.natCast_emod, Int.natCast_pow]
  rfl

private theorem unsigned_div {w : Nat} (x y : BitVec w) :
    unsigned (x / y) = unsigned x / unsigned y := by
  exact Int.natCast_ediv x.toNat y.toNat

private theorem unsigned_mod {w : Nat} (x y : BitVec w) :
    unsigned (x % y) = unsigned x % unsigned y := by
  exact Int.natCast_emod x.toNat y.toNat

private theorem unsigned_lt {w : Nat} (x y : BitVec w) :
    x < y ↔ unsigned x < unsigned y := BitVec.lt_def.trans Int.ofNat_lt.symm

private theorem unsigned_ypt (profile : Profile) (low : Int) (h : 0 ≤ low ∧ low < radix) :
    let part := 24451 * profile.scale * low / radix
    0 ≤ part ∧ part < 24451 * profile.scale := by
  cases profile <;> simp only [Profile.scale] <;>
    change (0 ≤ low ∧ low < 18446744073709551616) at h <;>
    first
    | change 0 ≤ 24451 * low / 18446744073709551616 ∧
        24451 * low / 18446744073709551616 < 24451
      omega
    | change 0 ≤ 782432 * low / 18446744073709551616 ∧
        782432 * low / 18446744073709551616 < 782432
      omega

private theorem signed_year_bounds (jul : Int) (hj : 0 ≤ jul ∧ jul ≤ 1381100000000000) :
    let y := yearShift - yearMultiplier * jul / radix
    (-9223372036854775808 : Int) ≤ y ∧ y + 1 < 9223372036854775808 := by
  change -9223372036854775808 ≤ 1890599307999 - 50504432782230121 * jul / 18446744073709551616 ∧
    1890599307999 - 50504432782230121 * jul / 18446744073709551616 + 1 < 9223372036854775808
  have lower : 0 ≤ 50504432782230121 * jul / 18446744073709551616 := by
    apply Int.ediv_nonneg <;> omega
  have upper : 50504432782230121 * jul / 18446744073709551616 < 4000000000000 := by
    apply Int.ediv_lt_of_lt_mul <;> omega
  omega

private theorem finish_refines (profile : Profile) (year part : Int)
    (hy : -9223372036854775808 ≤ year ∧ year + 1 < 9223372036854775808)
    (hp : 0 ≤ part ∧ part < 24451 * profile.scale) :
    finishWord profile (BitVec.ofInt 64 year) (BitVec.ofInt 32 part) = finish profile year part := by
  let early := part < 3952 * profile.scale
  let phase := if profile = .other ∧ early then 5980 * profile.scale else 30556 * profile.scale
  let n := (year % 4) * (16 * profile.scale) + phase - part
  let width := 2048 * profile.scale
  let month := n / width
  let rem := n % width
  let d := dayMultiplier profile * rem / radix
  let bump := if profile = .arm then 12 < month else early
  have widthPos : 0 < width := by cases profile <;> decide
  have widthSmall : width < 2 ^ (32 : Nat) := by cases profile <;> decide
  have pSmall : part < 2 ^ (32 : Nat) := by cases profile <;> dsimp [Profile.scale] at hp <;> omega
  have earlyEq : (BitVec.ofInt 32 part < BitVec.ofInt 32 (3952 * profile.scale)) ↔ early := by
    rw [unsigned_lt, unsigned_ofInt_eq hp.1 pSmall,
      unsigned_ofInt_eq (by cases profile <;> decide) (by cases profile <;> decide)]
  have phaseSmall : 0 ≤ phase ∧ phase < 2 ^ (32 : Nat) := by
    unfold phase
    split <;> cases profile <;> decide
  have nRange : 0 ≤ n ∧ n < 16 * width := by
    unfold n phase width
    split
    next h =>
      have h' := h.2
      dsimp [early] at h'
      cases profile <;> simp only [Profile.scale] at hp h' ⊢ <;> omega
    next =>
      cases profile <;> simp only [Profile.scale] at hp ⊢ <;> omega
  have nSmall : n < 2 ^ (32 : Nat) := by
    have : width ≤ 65536 := by cases profile <;> decide
    omega
  have nWord : (((BitVec.ofInt 64 year % 4) * BitVec.ofInt 64 (16 * profile.scale) +
      (BitVec.ofInt 32 phase).setWidth 64 - (BitVec.ofInt 32 part).setWidth 64).setWidth 32) =
      BitVec.ofInt 32 n := by
    have res : BitVec.ofInt 64 year % 4 = BitVec.ofInt 64 (year % 4) := by
      apply word_of_unsigned
      rw [unsigned_mod, unsigned_ofInt]
      change (year % 18446744073709551616) % 4 = year % 4
      exact Int.emod_emod_of_dvd _ (by decide)
    have promote (v : Int) (lo : 0 ≤ v) (hi : v < 2 ^ (32 : Nat)) :
        (BitVec.ofInt 32 v).setWidth 64 = BitVec.ofInt 64 v := by
      apply word_of_unsigned
      rw [unsigned_width, unsigned_ofInt_eq lo hi, Int.emod_eq_of_lt lo (by omega)]
    rw [res, promote phase phaseSmall.1 phaseSmall.2, promote part hp.1 pSmall,
      ← BitVec.ofInt_mul, ← BitVec.ofInt_add, ← ofInt_sub]
    apply word_of_unsigned
    rw [unsigned_width, unsigned_ofInt]
    change n % 18446744073709551616 % 4294967296 = n
    rw [Int.emod_emod_of_dvd _ (by decide : (4294967296 : Int) ∣ 18446744073709551616)]
    exact Int.emod_eq_of_lt nRange.1 nSmall
  have mRange : 0 ≤ month ∧ month < 16 := by
    exact ⟨Int.ediv_nonneg nRange.1 (by omega), Int.ediv_lt_of_lt_mul widthPos nRange.2⟩
  have mWord : BitVec.ofInt 32 n / BitVec.ofInt 32 width = BitVec.ofInt 32 month := by
    apply word_of_unsigned
    rw [unsigned_div, unsigned_ofInt_eq nRange.1 nSmall,
      unsigned_ofInt_eq (by omega : 0 ≤ width) widthSmall]
  have remRange : 0 ≤ rem ∧ rem < width :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos n widthPos⟩
  have remWord : ((BitVec.ofInt 32 n % BitVec.ofInt 32 width).setWidth 64) =
      BitVec.ofInt 64 rem := by
    apply word_of_unsigned
    rw [unsigned_width, unsigned_mod, unsigned_ofInt_eq nRange.1 nSmall,
      unsigned_ofInt_eq (by omega : 0 ≤ width) widthSmall]
    exact Int.emod_eq_of_lt remRange.1 (by omega)
  have dRange : 0 ≤ d ∧ d < 32 := by
    have remBound := remRange
    cases profile <;> change 0 ≤ rem ∧ rem < _ at remBound <;>
      dsimp [d, dayMultiplier, Profile.scale] <;>
      first
      | change 0 ≤ 275839163719021312 * rem / 18446744073709551616 ∧
          275839163719021312 * rem / 18446744073709551616 < 32
        change 0 ≤ rem ∧ rem < 2048 at remBound
        omega
      | change 0 ≤ 8619973866219416 * rem / 18446744073709551616 ∧
          8619973866219416 * rem / 18446744073709551616 < 32
        change 0 ≤ rem ∧ rem < 65536 at remBound
        omega
  have dWord : (high64 (mulWide64 (BitVec.ofInt 64 (dayMultiplier profile))
      (BitVec.ofInt 64 rem))).setWidth 32 = BitVec.ofInt 32 d := by
    apply word_of_unsigned
    rw [unsigned_width, unsigned_high, unsigned_wide,
      unsigned_ofInt_eq (by cases profile <;> decide) (by cases profile <;> decide),
      unsigned_ofInt_eq remRange.1 (by omega : rem < 2 ^ (64 : Nat))]
    exact Int.emod_eq_of_lt dRange.1 (by omega)
  have lateEq : ((12 : BitVec 32) < BitVec.ofInt 32 month) ↔ 12 < month := by
    rw [unsigned_lt, unsigned_ofInt_eq mRange.1 (by omega : month < 2 ^ (32 : Nat))]
    rfl
  have phaseEq : n = monthNumerator profile year part -
      (if profile = .other ∧ early then 24576 * profile.scale else 0) := by
    unfold n phase monthNumerator
    split <;> cases profile <;> simp only [Profile.scale] <;> omega
  have phaseWord :
      (if profile = .other ∧ early then BitVec.ofInt 32 (5980 * profile.scale)
        else BitVec.ofInt 32 (30556 * profile.scale)) = BitVec.ofInt 32 phase := by
    unfold phase
    split <;> rfl
  let wm := BitVec.ofInt 32 n / BitVec.ofInt 32 width
  let wd := (high64 (mulWide64 (BitVec.ofInt 64 (dayMultiplier profile))
    ((BitVec.ofInt 32 n % BitVec.ofInt 32 width).setWidth 64))).setWidth 32
  let wb := if profile = .arm then 12 < wm else early
  unfold finishWord
  simp only [earlyEq, phaseWord, nWord]
  change ({ year := (BitVec.ofInt 64 year + (if wb then 1 else 0)).toInt
            month := (if profile = .arm ∧ wb then wm - 12 else wm).toNat
            day := (wd + 1).toNat } : CivilDate) = _
  have mEq : wm = BitVec.ofInt 32 month := mWord
  have dEq : wd = BitVec.ofInt 32 d := by
    unfold wd
    rw [remWord, dWord]
  have bEq : wb ↔ bump := by
    unfold wb bump
    simp only [mEq, lateEq]
  simp only [bEq, mEq, dEq]
  -- Match the source's two phase choices with the abstract phase subtraction.
  have rhs : finish profile year part =
      ⟨year + (if bump then 1 else 0),
        (if profile = .arm ∧ bump then month - 12 else month).toNat, (d + 1).toNat⟩ := by
    unfold finish
    change (let num := monthNumerator profile year part -
          (if profile = .other ∧ early then 24576 * profile.scale else 0)
        let m := num / width
        let dd := dayMultiplier profile * (num % width) / radix
        let b := if profile = .arm then 12 < m else early
        (⟨year + (if b then 1 else 0),
          (if profile = .arm ∧ b then m - 12 else m).toNat, (dd + 1).toNat⟩ :
          CivilDate)) = _
    simp only [← phaseEq]
    rfl
  change ({ year := (BitVec.ofInt 64 year + (if bump then 1 else 0)).toInt
            month := (if profile = .arm ∧ bump then BitVec.ofInt 32 month - 12
              else BitVec.ofInt 32 month).toNat
            day := (BitVec.ofInt 32 d + 1).toNat } : CivilDate) =
    finish profile year part
  rw [rhs]
  apply CivilDate.ext
  · change (BitVec.ofInt 64 year + (if bump then 1 else 0)).toInt = _
    have word : (if bump then (1 : BitVec 64) else 0) = BitVec.ofInt 64 (if bump then 1 else 0) := by
      split <;> rfl
    rw [word, ← BitVec.ofInt_add]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> split <;> omega
  · change (if profile = .arm ∧ bump then BitVec.ofInt 32 month - 12
        else BitVec.ofInt 32 month).toNat = _
    split
    next h =>
      have ml : 12 < month := by simpa only [bump, h.1, ite_true] using h.2
      have word : (12 : BitVec 32) = BitVec.ofInt 32 12 := rfl
      rw [word, ← ofInt_sub, BitVec.toNat_ofInt,
        Int.emod_eq_of_lt (by omega : 0 ≤ month - 12) (by omega)]
    next h =>
      rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt mRange.1 (by omega)]
  · change (BitVec.ofInt 32 d + 1).toNat = _
    have word : (1 : BitVec 32) = BitVec.ofInt 32 1 := rfl
    rw [word, ← BitVec.ofInt_add, BitVec.toNat_ofInt,
      Int.emod_eq_of_lt (by omega : 0 ≤ d + 1) (by omega)]

theorem decodeWord_refines (profile : Profile) (day : BitVec 64) (bounds : InRange day.toInt) :
    decodeWord profile day = decode profile day.toInt := by
  let rev := dayShift - day.toInt
  let jul := julian rev
  let num := mulWide64 (BitVec.ofInt 64 yearMultiplier) (BitVec.ofInt 64 jul)
  have revRange : 0 ≤ rev ∧ rev ≤ 1381054434006885 := by
    change -690527216974164 ≤ day.toInt ∧ day.toInt ≤ 690527217032721 at bounds
    change 0 ≤ 690527217032721 - day.toInt ∧
      690527217032721 - day.toInt ≤ 1381054434006885
    omega
  have revEq : BitVec.ofInt 64 dayShift - day = BitVec.ofInt 64 rev := by
    unfold rev
    rw [ofInt_sub, BitVec.ofInt_toInt]
  have cenValue : unsigned (high64 (mulWide64 (BitVec.ofInt 64 centuryMultiplier)
      (BitVec.ofInt 64 rev))) = century rev := by
    rw [unsigned_high, unsigned_wide, unsigned_ofInt_eq (by decide) (by decide),
      unsigned_ofInt_eq revRange.1 (by omega)]
    rfl
  have cenEq := word_of_unsigned cenValue
  have cenDiv : high64 (mulWide64 (BitVec.ofInt 64 centuryMultiplier)
      (BitVec.ofInt 64 rev)) / 4 = BitVec.ofInt 64 (century rev / 4) := by
    apply word_of_unsigned
    rw [unsigned_div, cenValue]
    rfl
  have julWord : BitVec.ofInt 64 rev - high64 (mulWide64 (BitVec.ofInt 64 centuryMultiplier)
      (BitVec.ofInt 64 rev)) / 4 +
      high64 (mulWide64 (BitVec.ofInt 64 centuryMultiplier) (BitVec.ofInt 64 rev)) =
      BitVec.ofInt 64 jul := by
    rw [cenDiv, cenEq, ← ofInt_sub, ← BitVec.ofInt_add]
    rfl
  have julRange := julian_bounds rev revRange
  change 0 ≤ jul ∧ jul ≤ 1381100000000000 at julRange
  have numValue : unsigned num = yearMultiplier * jul := by
    unfold num
    rw [unsigned_wide, unsigned_ofInt_eq (by decide) (by decide),
      unsigned_ofInt_eq julRange.1 (by omega)]
  have yearWord : (BitVec.ofInt 128 yearShift - (num >>> (64 : Nat))).setWidth 64 =
      BitVec.ofInt 64 (yearShift - yearMultiplier * jul / radix) := by
    have high := word_of_unsigned ((unsigned_shift64 num).trans (congrArg (· / radix) numValue))
    rw [high, ← ofInt_sub]
    apply BitVec.eq_of_toNat_eq
    apply Int.ofNat_inj.mp
    change unsigned _ = unsigned _
    rw [unsigned_width, unsigned_ofInt, unsigned_ofInt]
    apply Int.emod_emod_of_dvd
    exact ⟨(2 : Int) ^ 64, by decide⟩
  let low := yearMultiplier * jul % radix
  have lowValue : unsigned (num.setWidth 64) = low := by
    rw [unsigned_width, numValue]
    rfl
  have lowRange : 0 ≤ low ∧ low < radix := by
    exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have partRange := unsigned_ypt profile low lowRange
  change 0 ≤ yearPart profile jul ∧ yearPart profile jul < 24451 * profile.scale at partRange
  have partWord :
      (high64 (mulWide64 (BitVec.ofInt 64 (24451 * profile.scale)) (num.setWidth 64))).setWidth 32 =
        BitVec.ofInt 32 (yearPart profile jul) := by
    apply word_of_unsigned
    rw [unsigned_width, unsigned_high, unsigned_wide,
      unsigned_ofInt_eq (by cases profile <;> decide) (by cases profile <;> decide), lowValue]
    change yearPart profile jul % 2 ^ (32 : Nat) = yearPart profile jul
    have h : 24451 * profile.scale < 2 ^ (32 : Nat) := by cases profile <;> decide
    exact Int.emod_eq_of_lt partRange.1 (by omega)
  unfold decodeWord
  simp only [revEq, julWord]
  change finishWord profile ((BitVec.ofInt 128 yearShift - (num >>> (64 : Nat))).setWidth 64)
    ((high64 (mulWide64 (BitVec.ofInt 64 (24451 * profile.scale)) (num.setWidth 64))).setWidth 32) =
    finish profile (yearShift - yearMultiplier * jul / radix) (yearPart profile jul)
  rw [yearWord, partWord]
  exact finish_refines profile _ _ (signed_year_bounds jul julRange) partRange

end Silmaril.Proofs.Numeric.BenJoffeFastDate64
