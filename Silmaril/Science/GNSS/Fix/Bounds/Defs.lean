module

public import Silmaril.Science.GNSS.Fix.Defs
public import Silmaril.Science.GNSS.Defs

/-! # Normalized observations and deterministic error allowances -/

@[expose] public section

namespace Silmaril.Science.GNSS.Fix

/-- Input to the error laws after the caller establishes a Cartesian frame and
a continuous time coordinate with a specific scale and origin. -/
structure MetricFix {Frame Clock : Type} (frame : Frame) (clock : Clock) where
  position : GNSS.Position frame
  time : GNSS.Instant clock

structure Allowance where
  positionMeters : ℝ
  timeSeconds : ℝ

variable {Frame Clock : Type} {frame : Frame} {clock : Clock}

/-- Obtain a complete metric fix using the caller's partial CRS and clock
interpretations. Validation or conversion failure prevents a metric fix. -/
def PartialFix.normalize {Position PositionRef Time TimeRef : Type}
    (report : PartialFix Position PositionRef Time TimeRef)
    (positionAt : Referenced Position PositionRef → Available (GNSS.Position frame))
    (timeAt : Referenced Time TimeRef → Available (GNSS.Instant clock)) :
    Available (MetricFix frame clock) := do
  let position ← report.position >>= positionAt
  let time ← report.time >>= timeAt
  return ⟨position, time⟩

/-- Absolute error in a single continuous clock coordinate. -/
def TimeWithin (reading truth : GNSS.Instant clock) (seconds : ℝ) : Prop :=
  |reading.seconds - truth.seconds| ≤ seconds

/-- Deterministic error relative to the supplied reference event. -/
def MetricFix.Within (reading truth : MetricFix frame clock) (allowance : Allowance) : Prop :=
  Geometry3.distance reading.position.meters truth.position.meters ≤ allowance.positionMeters ∧
    TimeWithin reading.time truth.time allowance.timeSeconds

/-- The measured edge needs to be associated with both an externally identified
grid epoch and the event whose actual edge time appears here. The capture is
expressed in the same continuous coordinate after any required calibration. -/
structure PulseCapture {Clock : Type} (clock : Clock) where
  epoch : GNSS.Instant clock
  edge : GNSS.Instant clock
  captured : GNSS.Instant clock

def PulseCapture.Aligned (value : PulseCapture clock) (seconds : ℝ) : Prop :=
  TimeWithin value.edge value.epoch seconds

def PulseCapture.CapturedWithin (value : PulseCapture clock) (seconds : ℝ) : Prop :=
  TimeWithin value.captured value.edge seconds

end Silmaril.Science.GNSS.Fix
