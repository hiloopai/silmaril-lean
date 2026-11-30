module

public import Silmaril.Formats.TZif.Defs

@[expose] public section

namespace Silmaril.Formats.TZif.Block

open Numeric.TimeZone Numeric.Timestamp

/-- Read the active wire type within an interval admitted by `toSchedule?`.
    Whole-second transition cuts are inclusive, including before the Unix epoch. -/
def localTypeAt? (block : Block) (start stop : Ticks .utcInstant .second) (instant : UnixTime) :
    Option LocalType := do
  let schedule ← block.toSchedule? start stop
  if schedule.start.ticks ≤ instant.ticks ∧ instant.ticks < schedule.stop.ticks then
    block.typeAtStart? (instant.ticks / TickUnit.second.nanosecondsPerTick)
  else none

end Silmaril.Formats.TZif.Block
