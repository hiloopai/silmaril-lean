module

public import Silmaril.Formats.TZif.Database.Defs
import Silmaril.Proofs.Formats.TZif.Database.Correctness

public section

namespace Silmaril.Formats.TZif.Database

open Numeric.Timestamp Numeric.TimeZone

/-- The named adapter has exactly the rules of the bounded explicit schedule,
    including its support endpoints and every interior cut. -/
theorem namedZone_schedule {block : Block} {name : String} {start stop : Ticks .utcInstant .second}
    {zone : NamedZone} (built : block.toNamedZone? name start stop = some zone) :
    ∃ schedule, block.toSchedule? start stop = some schedule ∧ zone.rules = .scheduled schedule :=
  Proofs.Formats.TZif.Database.namedZone_schedule built

end Silmaril.Formats.TZif.Database
