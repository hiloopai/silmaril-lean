module

public import Silmaril.Formats.Sqlite.DateTime.Effects.WindowsDST.Defs
import Silmaril.Formats.Sqlite.DateTime.Effects.Thms

public section

namespace Silmaril.Formats.Sqlite.DateTime.Effects.WindowsDST

open Silmaril.Formats.Sqlite.DateTime.WindowsDST

theorem direct_iff (time : UnixMillisecond) :
    directRange (unixEpoch + time.ticks) = true ↔ Direct time :=
  direct_range_unix_iff time.ticks

/-- Both models send the same whole second to the chosen provider on the
direct interval, without a year adjustment. -/
theorem direct_input (time : UnixMillisecond) (h : Direct time) :
    localtimeInput { iJD := some (unixEpoch + time.ticks) } = ⟨(querySecond time).ticks, 0⟩ := by
  rw [localtime_input_direct _ _ rfl ((direct_iff time).2 h), localtime_second_unix _ h.1]
  rfl

end Silmaril.Formats.Sqlite.DateTime.Effects.WindowsDST
