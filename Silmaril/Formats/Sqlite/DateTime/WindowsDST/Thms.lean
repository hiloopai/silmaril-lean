module

public import Silmaril.Formats.Sqlite.DateTime.WindowsDST.Defs
import Silmaril.Proofs.Formats.Sqlite.DateTime.WindowsDST.Comparison

public section

namespace Silmaril.Formats.Sqlite.DateTime.WindowsDST

/-- The UTC and Eastern local years can differ for the first five UTC hours
    of January 1. Both year selections give standard time on that interval. -/
theorem Season.newYear_offsets (previous current : Season) (year : Int) (time : UnixSecond)
    (h : Numeric.Gregorian.yearStart year * 86400 ≤ time.ticks ∧
      time.ticks < Numeric.Gregorian.yearStart year * 86400 + 18000) :
    previous.offsetSeconds (year - 1) time = -18000 ∧
      current.offsetSeconds year time = -18000 :=
  Proofs.Formats.Sqlite.DateTime.WindowsDST.newYear_offsets previous current year time h

/-- Two selected recurrences disagree precisely between their spring cuts or
    between their autumn cuts. -/
theorem Season.offsetSeconds_ne_iff (left right : Season) (year : Int) (time : UnixSecond) :
    left.offsetSeconds year time ≠ right.offsetSeconds year time ↔
      left.DifferenceWindow right year time :=
  Proofs.Formats.Sqlite.DateTime.WindowsDST.offsetSeconds_ne_iff left right year time

theorem direct_year_bounds {time : UnixMillisecond} (h : Direct time) :
    1970 ≤ utcYear (querySecond time) ∧ utcYear (querySecond time) ≤ 2038 :=
  Proofs.Formats.Sqlite.DateTime.WindowsDST.direct_year_bounds h

theorem localtimeDirect?_outside (backend : OffsetBackend) {time : UnixMillisecond}
    (h : ¬ Direct time) : localtimeDirect? backend time = none := by
  simp [localtimeDirect?, h]

/-- Over the direct range, the returned civil readings agree exactly when the
    backend responses agree at the whole second SQLite queries. -/
theorem localtimeDirect?_eq_iff (left right : OffsetBackend) {time : UnixMillisecond}
    (h : Direct time) :
    localtimeDirect? left time = localtimeDirect? right time ↔
      left (querySecond time) = right (querySecond time) :=
  Proofs.Formats.Sqlite.DateTime.WindowsDST.localtimeDirect?_eq_iff left right h

/-- Classify every direct millisecond, including both cut boundaries, for any
    pair of the three profiles. -/
theorem Profile.localtimeDirect?_ne_iff (left right : Profile) {time : UnixMillisecond}
    (h : Direct time) :
    let query := querySecond time
    let year := utcYear query
    localtimeDirect? left.backend time ≠ localtimeDirect? right.backend time ↔
      (left.season year).DifferenceWindow (right.season year) year query := by
  rw [ne_eq, localtimeDirect?_eq_iff _ _ h]
  simpa only [Profile.backend, Option.some.injEq] using Season.offsetSeconds_ne_iff _ _ _ _

/-- The dated Vista profile agrees with the New York reference from the 1987
    season through the end of the direct range, under its row-selection assumption. -/
theorem vista2007_agrees_since_1987 {time : UnixMillisecond} (h : Direct time)
    (year : 1987 ≤ utcYear (querySecond time)) :
    localtimeDirect? Profile.vista2007.backend time = localtimeDirect? Profile.newYork.backend time :=
  Proofs.Formats.Sqlite.DateTime.WindowsDST.vista2007_agrees_since_1987 h year

end Silmaril.Formats.Sqlite.DateTime.WindowsDST
