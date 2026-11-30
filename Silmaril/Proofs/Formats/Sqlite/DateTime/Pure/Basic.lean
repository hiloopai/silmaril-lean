module

public import Silmaril.Formats.Sqlite.DateTime.Pure.Defs
import Silmaril.Formats.Sqlite.DateTime.Thms

public section

namespace Silmaril.Proofs.Formats.Sqlite.DateTime.Pure

open Silmaril.Formats.Sqlite.DateTime
open Silmaril.Formats.Sqlite.DateTime.Pure
open Silmaril.Numeric.Gregorian (CivilDate)

theorem finish_valid {argc : Nat} {input state : DateState}
    (h : finish argc input = .ok state) : ∃ jd, state.iJD = some jd ∧ 0 ≤ jd ∧ jd ≤ maxIJD := by
  unfold finish at h
  split at h
  next computed hfinish =>
    cases h
    unfold DateState.finish at hfinish
    generalize he : input.computeJD = computedInput at hfinish
    cases herror : computedInput.error <;> cases hjd : computedInput.iJD <;>
      simp_all [bind, pure, throw, throwThe, MonadExceptOf.throw, Except.pure, Except.bind]
    rename_i jd
    cases hrange : validIJD jd <;> simp_all
    have ⟨hmin, hmax⟩ := (validIJD_iff jd).mp hrange
    refine ⟨jd, ?_, hmin, hmax⟩
    split at hfinish <;> cases hfinish <;> first | rfl | assumption
  next => cases h
  next => cases h

theorem shiftMonth_coordinate (date : CivilDate) (years months : Int) :
    let shifted := shiftCivilMonth date years months
    12 * shifted.year + (shifted.month : Int) - 1 =
      12 * date.year + (date.month : Int) - 1 + 12 * years + months := by
  simp only [shiftCivilMonth, Int.natCast_add_one]
  omega

theorem shiftMonth_month_bounds (date : CivilDate) (years months : Int) :
    1 ≤ (shiftCivilMonth date years months).month ∧
      (shiftCivilMonth date years months).month ≤ 12 := by
  simp only [shiftCivilMonth]
  omega

theorem unixSeconds_eq_floor (jd : IJD) (h : 0 ≤ jd) :
    unixSeconds jd = (jd - unixEpoch) / 1000 := by
  rw [unixSeconds, Int.tdiv_eq_ediv_of_nonneg h]
  change jd / 1000 - 210866760000 = (jd - 210866760000 * 1000) / 1000
  rw [Int.sub_mul_ediv_right _ _ (by decide)]

end Silmaril.Proofs.Formats.Sqlite.DateTime.Pure
