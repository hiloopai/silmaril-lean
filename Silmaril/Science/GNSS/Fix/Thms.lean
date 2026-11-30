module

public import Silmaril.Science.GNSS.Fix.Bounds.Defs
import Silmaril.Proofs.Science.GNSS.Fix

@[expose] public section

namespace Silmaril.Science.GNSS.Fix

variable {Frame Clock : Type} {frame : Frame} {clock : Clock}

/-- Two readings of the same reference event differ by at most their summed
deterministic allowances, in each of the common position and time coordinates. -/
theorem readings_within {first second truth : MetricFix frame clock} {a b : Allowance}
    (ha : first.Within truth a) (hb : second.Within truth b) :
    first.Within second ⟨a.positionMeters + b.positionMeters, a.timeSeconds + b.timeSeconds⟩ :=
  Proofs.Science.GNSS.Fix.readings_within ha hb

/-- Alignment to a separately supplied epoch and capture error for the associated
edge compose into an absolute error bound on the resulting time tag. -/
theorem pulse_time_within (pulse : PulseCapture clock) {alignment capture : ℝ}
    (ha : pulse.Aligned alignment) (hc : pulse.CapturedWithin capture) :
    TimeWithin pulse.captured pulse.epoch (capture + alignment) :=
  Proofs.Science.GNSS.Fix.pulse_time_within pulse ha hc

end Silmaril.Science.GNSS.Fix
