module

public import Silmaril.Formats.Sqlite.DateTime.Pure.Defs
import Silmaril.Proofs.Formats.Sqlite.DateTime.Pure.Basic

/-! Checked laws for the pure stages, without a C refinement relation. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.Pure

open Numeric.Gregorian (CivilDate)

/-- Every successful finish supplies an iJD within SQLite's final grid. -/
theorem finish_valid {argc : Nat} {input state : DateState}
    (h : finish argc input = .ok state) : ∃ jd, state.iJD = some jd ∧ 0 ≤ jd ∧ jd ≤ maxIJD :=
  Proofs.Formats.Sqlite.DateTime.Pure.finish_valid h

/-- Calendar shifts compose in the linear, zero-based month coordinate. -/
theorem shiftMonth_coordinate (date : CivilDate) (years months : Int) :
    let shifted := shiftCivilMonth date years months
    12 * shifted.year + (shifted.month : Int) - 1 =
      12 * date.year + (date.month : Int) - 1 + 12 * years + months :=
  Proofs.Formats.Sqlite.DateTime.Pure.shiftMonth_coordinate date years months

theorem shiftMonth_month_bounds (date : CivilDate) (years months : Int) :
    1 ≤ (shiftCivilMonth date years months).month ∧
      (shiftCivilMonth date years months).month ≤ 12 :=
  Proofs.Formats.Sqlite.DateTime.Pure.shiftMonth_month_bounds date years months

theorem shiftMonth_day (date : CivilDate) (years months : Int) :
    (shiftCivilMonth date years months).day = date.day := rfl

/-- Clearing civil caches during iJD shifts preserves the raw flag and the floor debt. -/
theorem shiftIJD_raw_floor (state : DateState) (delta : Int) :
    (shiftIJD state delta).rawSeconds = state.rawSeconds ∧
      (shiftIJD state delta).nFloor = state.nFloor :=
  ⟨rfl, rfl⟩

theorem shiftIJD_comp (state : DateState) (a b : Int) :
    shiftIJD (shiftIJD state a) b = shiftIJD state (a + b) := by
  cases state with | mk jd _ _ _ _ _ _ _ _ _ =>
    cases jd <;> simp [shiftIJD, DateState.clearYMD_HMS_TZ, Int.add_assoc]

/-- On the nonnegative iJD grid, SQLite's integer Unix epoch rounds down,
including fractional instants before 1970. -/
theorem unixSeconds_eq_floor (jd : IJD) (h : 0 ≤ jd) :
    unixSeconds jd = (jd - unixEpoch) / 1000 :=
  Proofs.Formats.Sqlite.DateTime.Pure.unixSeconds_eq_floor jd h

/-- Replay of the residual is exact once the calendar anchor is fixed. -/
theorem Difference.replay_residual (negative : Bool) (years months : Int) (target anchor : IJD) :
    anchor + (Difference.fromAnchor negative years months target anchor).signedResidual = target := by
  cases negative <;> simp [Difference.signedResidual, Difference.fromAnchor, Int.neg_sub,
    Int.add_comm anchor, Int.sub_add_cancel]

end Silmaril.Formats.Sqlite.DateTime.Pure
