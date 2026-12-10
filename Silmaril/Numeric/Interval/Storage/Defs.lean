module

public import Silmaril.Numeric.Interval.Defs
public import Silmaril.Numeric.Approx.Ball.Binary.Defs

/-! # Checked storage of a bounded interval as a floating-point ball -/

@[expose] public section

namespace Silmaril.Numeric.Interval

open Ieee754 Approx

/-- Round the midpoint to nearest even, then account for its displacement
before rounding the radius upwards. Reject nonfinite storage. -/
def toBinaryBall? {F : Std.Interchange} (G : Std.Interchange) (i : Interval F) :
    Option (Ball (Binary G) (Binary G)) := do
  let q ← i.toBall?
  let center := (Binary.ofRatWith (F := G) .nearestTiesToEven q.center).value
  q.withBinaryRadius? G center

end Silmaril.Numeric.Interval
