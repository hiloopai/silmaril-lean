module

public import Silmaril.Numeric.Gregorian.JoffeJanuary.Defs
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms
import Silmaril.Numeric.Gregorian.DateConversionReferences.Thms
import Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary.Leap
import Init.Data.SInt.Lemmas
import all Std.Time.Date.Unit.Month
import all Std.Time.Internal.UnitVal

public section

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeJanuary
open Silmaril.Numeric.Gregorian.DateConversionReferences
open Silmaril.Numeric.Gregorian.Internal (monthStart)

private theorem reciprocal {n : Int} (bounds : 0 ≤ n ∧ n ≤ 146099) :
    let p := 2939745 * n
    p / 4294967296 = n / 1461 ∧ p % 4294967296 / 2939745 = n % 1461 := by
  dsimp only
  let q := n / 1461
  let r := n % 1461
  let tail := 2939745 * r + 149 * q
  have qFit : 0 ≤ q ∧ q ≤ 99 := by dsimp only [q]; omega
  have rFit : 0 ≤ r ∧ r ≤ 1460 := by dsimp only [r]; omega
  have splitProduct : 2939745 * n = 4294967296 * q + tail := by dsimp only [tail, q, r]; omega
  have tailFit : 0 ≤ tail ∧ tail < 4294967296 := by dsimp only [tail]; omega
  have high : 2939745 * n / 4294967296 = q := by
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 4294967296)]
    omega
  refine ⟨high, ?_⟩
  rw [Int.emod_def, high, Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 2939745)]
  dsimp only [tail] at splitProduct
  omega

private def civilMonthDay (t : Int) : Nat × Nat :=
  let u := 2141 * t + 197913
  let j : Int := if t ≥ 306 then 1 else 0
  ((u / 65536 - 12 * j).toNat, (u % 65536 / 2141 + 1).toNat)

private def januaryOrdinal (t : Int) (leap : Bool) : Int :=
  if t ≥ 306 then t - 305 else t + 60 + (if leap then 1 else 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem offsets (leap : Bool) :
    ∀ t : Fin 366,
      monthStart leap ((civilMonthDay t.val).1 - 1) + (civilMonthDay t.val).2 =
        januaryOrdinal t.val leap := by
  cases leap <;> decide

theorem timeRsOrdinal_eq (day : Int32) (range : TimeRsInRange day.toInt) :
    timeRsOrdinal day = ordinalWithLeap day.toInt := by
  let n := day.toInt + 365961968
  let n₁ := 4 * n + 3
  let c := n₁ / 146097
  let n₂ := 4 * (n₁ % 146097 / 4) + 3
  let z := n₂ / 1461
  let t := n₂ % 1461 / 4
  let j : Int := if t ≥ 306 then 1 else 0
  let y := 100 * c + z - 1000000 + j
  let ref := CivilDate.ofEpochDay day.toInt
  change 0 ≤ n ∧ n ≤ 1073741823 at range
  have nFit : n % 4294967296 = n := Int.emod_eq_of_lt range.1 (by omega)
  have n₁Fit : n₁ % 4294967296 = n₁ := Int.emod_eq_of_lt (by dsimp only [n₁]; omega)
    (by dsimp only [n₁]; omega)
  have n₂Fit : 0 ≤ n₂ ∧ n₂ ≤ 146099 := by dsimp only [n₂]; omega
  have tFit : 0 ≤ t ∧ t < 366 := by dsimp only [t]; omega
  obtain ⟨high, low⟩ := reciprocal n₂Fit
  have rebase : day.toInt + 146097 * 2418 + NeriSchneider.dayShift = n := by
    dsimp only [NeriSchneider.dayShift, n]
    omega
  have civil : (⟨100 * c + z - 32800 + j, (civilMonthDay t).1, (civilMonthDay t).2⟩ : CivilDate) =
      {ref with year := ref.year + 400 * 2418} := by
    have := NeriSchneider.decode_exact (day.toInt + 146097 * 2418)
    rw [CivilDate.ofEpochDay_shift400] at this
    unfold NeriSchneider.decode at this
    rw [rebase] at this
    exact this
  have yEq : y = ref.year := by
    have h := congrArg CivilDate.year civil
    change 100 * c + z - 32800 + j = ref.year + 400 * 2418 at h
    dsimp only [y]
    omega
  have mEq : (civilMonthDay t).1 = ref.month := congrArg CivilDate.month civil
  have dEq : (civilMonthDay t).2 = ref.day := congrArg CivilDate.day civil
  have yFit : -2 ^ 31 ≤ y ∧ y < 2 ^ 31 := by
    have cFit : 0 ≤ c ∧ c < 30000 := by dsimp only [c, n₁]; omega
    have zFit : 0 ≤ z ∧ z ≤ 99 := by dsimp only [z]; omega
    dsimp only [y, j]
    split <;> omega
  have enc := CivilDate.toEpochDay?_ofEpochDay day.toInt
  change ref.toEpochDay? = some day.toInt at enc
  rw [CivilDate.toEpochDay?, ite_eq_left (CivilDate.ofEpochDay_valid _), Option.some.injEq] at enc
  let i : Fin 366 := ⟨t.toNat, by omega⟩
  have castT : (i.val : Int) = t := Int.toNat_of_nonneg tFit.1
  have offset := offsets (isLeapYear ref.year) i
  rw [castT, mEq, dEq] at offset
  have ordEq : januaryOrdinal t (isLeapYear ref.year) = day.toInt - yearStart ref.year + 1 := by
    omega
  dsimp only [n, n₁] at nFit n₁Fit
  dsimp only [n₂, n₁, n] at high low
  simp only [timeRsOrdinal, ordinalWithLeap, nFit, n₁Fit, high, low]
  change ((⟨(Int32.ofInt y).toInt,
    (januaryOrdinal t (centuryLeap (Int32.ofInt y).toInt)).toNat⟩ : OrdinalDate),
    centuryLeap (Int32.ofInt y).toInt) = _
  rw [Int32.toInt_ofInt_of_le yFit.1 yFit.2, centuryLeap_eq, yEq, ordEq]
  rfl

end Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary
