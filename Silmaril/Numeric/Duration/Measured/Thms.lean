module

public import Silmaril.Numeric.Duration.Measured.Defs
import Silmaril.Proofs.Numeric.Duration.Measured

public section

namespace Silmaril.Numeric.Duration.Measured

variable {clock : Clock} {origin : Origin clock}

namespace Interval

theorem add_contains {left right : Interval clock origin} {a b : Int}
    (ha : left.Contains a) (hb : right.Contains b) : (left.add right).Contains (a + b) :=
  ⟨Int.add_le_add ha.1 hb.1, Int.add_le_add ha.2 hb.2⟩

theorem subtract_contains {start stop : Interval clock origin} {a b : Int}
    (ha : start.Contains a) (hb : stop.Contains b) : (stop.subtract start).Contains (b - a) :=
  ⟨Int.sub_le_sub hb.1 ha.2, Int.sub_le_sub hb.2 ha.1⟩

end Interval

namespace Reading

/-- Soundness is conditional on both underlying clock coordinates satisfying their accuracy contracts. -/
theorem elapsed_contains {start stop : Reading clock origin} {a b : Int}
    (ha : start.possible.Contains a) (hb : stop.possible.Contains b) :
    (start.elapsed stop).Contains (b - a) :=
  Interval.subtract_contains ha hb

/-- Adding adjacent elapsed intervals accounts twice for the shared reading's
    uncertainty. Subtracting the outer endpoints yields an interval inside that sum. -/
theorem elapsed_within_compose (start middle stop : Reading clock origin) :
    (start.elapsed stop).Within ((start.elapsed middle).add (middle.elapsed stop)) :=
  Proofs.Numeric.Duration.Measured.elapsed_within_compose start middle stop

/-- Two adjacent elapsed intervals enclose their sum for any admissible underlying readings. -/
theorem compose_contains {start middle stop : Reading clock origin} {a b c : Int}
    (ha : start.possible.Contains a) (hb : middle.possible.Contains b)
    (hc : stop.possible.Contains c) :
    ((start.elapsed middle).add (middle.elapsed stop)).Contains (c - a) := by
  have sum := Interval.add_contains (elapsed_contains ha hb) (elapsed_contains hb hc)
  rwa [show b - a + (c - b) = c - a by omega] at sum

end Reading

end Silmaril.Numeric.Duration.Measured
