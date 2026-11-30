module

public import Silmaril.Numeric.DayIndex.Defs
public import Silmaril.Numeric.Gregorian.ISODate.Defs

public section

namespace Silmaril.Numeric.Gregorian.WeekDate

/-- Decoding an ISO week date preserves the common Monday-based weekday. -/
theorem weekday_ofEpochDay (day : DayIndex) :
    (ofEpochDay day).weekday = (DayIndex.weekday day).toNat := by
  dsimp only [ofEpochDay, weekYearStart, DayIndex.weekday]
  unfold DayIndex at *
  omega

end Silmaril.Numeric.Gregorian.WeekDate
