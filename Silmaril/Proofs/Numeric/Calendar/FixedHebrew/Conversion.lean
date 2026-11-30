module

public import Silmaril.Numeric.Calendar.FixedHebrew.Defs

public section

namespace Silmaril.Proofs.Numeric.Calendar.FixedHebrew

open Silmaril.Numeric
open Silmaril.Numeric.Calendar.FixedHebrew
open Silmaril.Numeric.Calendar.FixedHebrew.Internal
open Silmaril.Numeric.Ieee754.Bisection (lastLE lastLE_spec)

private theorem monthsBefore_succ (year : Int) :
    monthsBefore (year + 1) - monthsBefore year = if isLeapYear year then 13 else 12 := by
  have h : (235 * year + 1) % 19 = (7 * year + 1) % 19 := by
    rw [show 235 * year + 1 = (7 * year + 1) + year * 12 * 19 by omega, Int.add_mul_emod_self_right]
  unfold monthsBefore isLeapYear
  rw [show year + 1 - 1 = year by omega]
  split <;> simp_all only [decide_eq_true_eq] <;> omega

/-- Bound the interval between starts using only the molad's weekday and parts.
    An interval of 12 or 13 mean months and the two stages of postponement
    suffice, independently of the particular AM year. -/
private theorem postponed_interval (previousLeap leap nextLeap : Bool) (weekday parts : Int)
    (wlo : 0 ≤ weekday) (whi : weekday < 7) (plo : 0 ≤ parts) (phi : parts < 25920) :
    let next := parts + (if leap then 13 else 12) * 765433
    let advance := next / 25920
    let length := advance + postponement leap nextLeap ((weekday + advance) % 7) (next % 25920) -
      postponement previousLeap leap weekday parts
    if leap then 383 ≤ length ∧ length ≤ 385 else 353 ≤ length ∧ length ≤ 355 := by
  have weekdays : weekday = 0 ∨ weekday = 1 ∨ weekday = 2 ∨ weekday = 3 ∨
      weekday = 4 ∨ weekday = 5 ∨ weekday = 6 := by omega
  cases leap
  · have advance : (parts + 9185196) / 25920 = 354 ∨
        (parts + 9185196) / 25920 = 355 := by omega
    rcases weekdays with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases advance with h | h <;>
      simp [postponement, h] <;> (repeat' split) <;> omega
  · have advance : (parts + 9950629) / 25920 = 383 ∨
        (parts + 9950629) / 25920 = 384 := by omega
    rcases weekdays with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases advance with h | h <;>
      simp [postponement, h] <;> (repeat' split) <;> omega

theorem daysInYear_bounds (year : Int) :
    if isLeapYear year then 383 ≤ daysInYear year ∧ daysInYear year ≤ 385
    else 353 ≤ daysInYear year ∧ daysInYear year ≤ 355 := by
  have hmonths := monthsBefore_succ year
  have hmolad : moladParts (year + 1) =
      moladParts year + (if isLeapYear year then 13 else 12) * 765433 := by
    unfold moladParts
    omega
  let advance : Int := (if isLeapYear year then 13 else 12) * 765433
  change moladParts (year + 1) = moladParts year + advance at hmolad
  let parts := moladParts year % 25920
  let day := moladParts year / 25920
  have hday : moladParts (year + 1) / 25920 = day + (parts + advance) / 25920 := by
    dsimp [day, parts]
    rw [hmolad]
    omega
  have hp : moladParts (year + 1) % 25920 = (parts + advance) % 25920 := by
    rw [hmolad]
    exact (Int.emod_add_emod _ _ _).symm
  have h := postponed_interval (isLeapYear (year - 1)) (isLeapYear year)
    (isLeapYear (year + 1)) (day % 7) parts (by omega) (by omega)
    (by dsimp [parts]; omega) (by dsimp [parts]; omega)
  unfold daysInYear startOffset
  dsimp
  rw [hday, hp, show year + 1 - 1 = year by omega]
  simp only [Int.emod_add_emod] at h
  dsimp only [advance, day, parts] at h ⊢
  cases hl : isLeapYear year <;> simp only [hl, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> omega

private theorem monthStart_end (year : Int) : (monthStart year 13 : Int) = daysInYear year := by
  have h := daysInYear_bounds year
  rcases hl : isLeapYear year with _ | _ <;> simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
  · have hy : daysInYear year = 353 ∨ daysInYear year = 354 ∨ daysInYear year = 355 := by omega
    rcases hy with hy | hy | hy <;> simp [monthStart, monthAt, daysInMonth, hl, hy]
  · have hy : daysInYear year = 383 ∨ daysInYear year = 384 ∨ daysInYear year = 385 := by omega
    rcases hy with hy | hy | hy <;> simp [monthStart, monthAt, daysInMonth, hl, hy]

private theorem yearStart_mono (epoch : DayIndex) : StrictMono (yearStart epoch) := by
  apply strictMono_int_of_lt_succ
  intro year
  have h := daysInYear_bounds year
  unfold daysInYear at h
  unfold yearStart DayIndex
  split at h <;> omega

private theorem monthStart_mono (year : Int) : Monotone (monthStart year) :=
  monotone_nat_of_le_succ (fun i => by simp [monthStart])

private theorem monthAt_index {month : Nat} (lo : 1 ≤ month) (hi : month ≤ 13) :
    monthAt (monthIndex month) = month := by
  unfold monthAt monthIndex
  split <;> split <;> omega

private theorem monthIndex_lt {month : Nat} (hi : month ≤ 13) : monthIndex month < 13 := by
  unfold monthIndex
  split <;> omega

private theorem represents_iff {epoch day : DayIndex} {date : CivilDate} :
    date.Represents epoch day ↔ date.Valid ∧
      day = yearStart epoch date.year + monthStart date.year (monthIndex date.month) + date.day - 1 := by
  by_cases h : date.Valid <;> simp [CivilDate.Represents, CivilDate.toEpochDay?, h, eq_comm]

theorem represents_year_bounds {epoch day : DayIndex} {date : CivilDate}
    (h : date.Represents epoch day) :
    yearStart epoch date.year ≤ day ∧ day < yearStart epoch (date.year + 1) := by
  obtain ⟨⟨_, mlo, mhi, dlo, dhi⟩, rfl⟩ := represents_iff.mp h
  have hlen := monthStart_mono date.year (Nat.succ_le_of_lt (monthIndex_lt mhi))
  rw [monthStart, monthAt_index mlo mhi] at hlen
  have hend := monthStart_end date.year
  unfold yearStart daysInYear DayIndex at *
  omega

private theorem yearStart_first (epoch : DayIndex) : yearStart epoch 1 = epoch := by
  have hz : startOffset 1 = 0 := by decide
  simp [yearStart, hz]

private theorem represents_ge_epoch {epoch day : DayIndex} {date : CivilDate}
    (h : date.Represents epoch day) : epoch ≤ day := by
  have hy := (represents_iff.mp h).1.1
  rw [← yearStart_first epoch]
  exact ((yearStart_mono epoch).monotone hy).trans (represents_year_bounds h).1

/-- Each successive Tishri is at least one day later, giving a finite
    search bound in the number of days since the epoch. -/
private theorem yearStart_lower (epoch : DayIndex) (n : Nat) :
    epoch + (n : Int) ≤ yearStart epoch ((n : Int) + 1) := by
  induction n with
  | zero => simp [yearStart_first]
  | succ n ih =>
    have h := yearStart_mono epoch (show (n : Int) + 1 < ((n + 1 : Nat) : Int) + 1 by omega)
    unfold DayIndex at *
    omega

theorem exists_represents_iff {epoch day : DayIndex} :
    (∃ date : CivilDate, date.Represents epoch day) ↔ epoch ≤ day := by
  refine ⟨fun ⟨_, h⟩ => represents_ge_epoch h, fun h => ?_⟩
  let upper := (day - epoch).toNat + 1
  let yearAt := fun n : Nat => (n : Int) + 1
  let starts := yearStart epoch ∘ yearAt
  have left : starts 0 ≤ day := by simpa [starts, yearAt, yearStart_first] using h
  have right : day < starts upper := by
    have := yearStart_lower epoch upper
    unfold DayIndex at *
    dsimp only [starts, Function.comp_apply, yearAt, upper] at *
    omega
  let i := lastLE starts day 0 upper
  obtain ⟨_, _, ylo, yhi⟩ := lastLE_spec starts day 0 upper (by simp [upper]) left right
  change starts i ≤ day at ylo
  change day < starts (i + 1) at yhi
  let year := yearAt i
  let offset := (day - yearStart epoch year).toNat
  have ylo' : yearStart epoch year ≤ day := ylo
  have yhi' : day < yearStart epoch (year + 1) := by
    simpa [starts, yearAt, year, Int.add_right_comm] using yhi
  have stop : offset < monthStart year 13 := by
    have := monthStart_end year
    unfold yearStart daysInYear DayIndex at *
    dsimp only [offset, yearStart]
    omega
  let j := lastLE (monthStart year) offset 0 13
  obtain ⟨_, jhi, mlo, mhi⟩ :=
    lastLE_spec (monthStart year) offset 0 13 (by decide) (Nat.zero_le _) stop
  change j < 13 at jhi
  change monthStart year j ≤ offset at mlo
  change offset < monthStart year (j + 1) at mhi
  rw [monthStart] at mhi
  refine ⟨⟨year, monthAt j, offset - monthStart year j + 1⟩,
    represents_iff.mpr ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · dsimp [year, yearAt]
    omega
  · change 1 ≤ monthAt j
    unfold monthAt
    split <;> omega
  · change monthAt j ≤ 13
    unfold monthAt
    split <;> omega
  · exact Nat.succ_pos _
  · change offset - monthStart year j + 1 ≤ daysInMonth year (monthAt j)
    omega
  · have idx : monthIndex (monthAt j) = j := by
      unfold monthAt monthIndex
      split <;> split <;> omega
    dsimp only
    rw [idx]
    unfold DayIndex at *
    dsimp only [offset] at *
    omega

theorem represents_unique {epoch day : DayIndex} {first second : CivilDate}
    (hfirst : first.Represents epoch day) (hsecond : second.Represents epoch day) :
    first = second := by
  have hy : first.year = second.year := by
    have hf := represents_year_bounds hfirst
    have hs := represents_year_bounds hsecond
    rcases lt_trichotomy first.year second.year with h | h | h
    · have hb := (yearStart_mono epoch).monotone (by omega : first.year + 1 ≤ second.year)
      exact (not_lt_of_ge (hb.trans hs.1) hf.2).elim
    · exact h
    · have hb := (yearStart_mono epoch).monotone (by omega : second.year + 1 ≤ first.year)
      exact (not_lt_of_ge (hb.trans hf.1) hs.2).elim
  obtain ⟨⟨_, fml, fmh, fdl, fdh⟩, feq⟩ := represents_iff.mp hfirst
  obtain ⟨⟨_, sml, smh, sdl, sdh⟩, seq⟩ := represents_iff.mp hsecond
  rw [← hy] at seq sdh
  have ordered (a b : Nat) (alo : 1 ≤ a) (ahi : a ≤ 13)
      (hlt : monthIndex a < monthIndex b) :
      monthStart first.year (monthIndex a) + daysInMonth first.year a ≤
        monthStart first.year (monthIndex b) := by
    simpa only [monthStart, monthAt_index alo ahi] using
      (monthStart_mono first.year (Nat.succ_le_of_lt hlt))
  have hm : monthIndex first.month = monthIndex second.month := by
    rcases lt_trichotomy (monthIndex first.month) (monthIndex second.month) with h | h | h
    · have := ordered _ _ fml fmh h
      unfold DayIndex at *
      omega
    · exact h
    · have := ordered _ _ sml smh h
      unfold DayIndex at *
      omega
  have hm' : first.month = second.month := by
    simpa only [monthAt_index fml fmh, monthAt_index sml smh] using congrArg monthAt hm
  rw [hm] at feq
  apply CivilDate.ext hy hm'
  unfold DayIndex at *
  omega

end Silmaril.Proofs.Numeric.Calendar.FixedHebrew
