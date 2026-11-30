module

public import Silmaril.Numeric.Duration.Measured.Defs

public section

namespace Silmaril.Proofs.Numeric.Duration.Measured

open Silmaril.Numeric.Duration.Measured

variable {clock : Clock} {origin : Origin clock}

theorem elapsed_within_compose (start middle stop : Reading clock origin) :
    (start.elapsed stop).Within ((start.elapsed middle).add (middle.elapsed stop)) := by
  have ordered := middle.possible.ordered
  unfold Interval.Within Interval.add Reading.elapsed Interval.subtract
  dsimp only
  omega

end Silmaril.Proofs.Numeric.Duration.Measured
