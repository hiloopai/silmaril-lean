module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Ideal civil code pseudorange at a single reception epoch -/

@[expose] public section

namespace Silmaril.Science.GNSS

open scoped RealInnerProductSpace

noncomputable section

/-- Seconds from the origin of a continuous reference clock coordinate. -/
structure Instant {Clock : Type} (clock : Clock) where
  seconds : ℝ

/-- Local clock reading minus the reference coordinate at the same instant, in seconds. -/
structure ClockBias {Clock : Type} (clock : Clock) where
  seconds : ℝ

/-- Cartesian metres in a common orthonormal chart, including a common origin. -/
structure Position {Frame : Type} (frame : Frame) where
  meters : EuclideanSpace ℝ (Fin 3)

variable {Sat Frame Clock : Type} {frame : Frame} {clock : Clock}

structure ReceiverState {Frame Clock : Type} (frame : Frame) (clock : Clock) where
  position : Position frame
  bias : ClockBias clock

/-- Provider data for one signal. The position is the satellite's at emission,
expressed in the chart used by the receiver at reception. The clock bias is at emission.
The half-open validity interval applies to emission and covers both values. -/
structure SatelliteSample {Frame Clock : Type} (frame : Frame) (clock : Clock) where
  position : Position frame
  bias : ClockBias clock
  healthy : Bool
  validFrom : Instant clock
  validUntil : Instant clock

/-- The query supplies the satellite ID, emission instant, and reception instant, in that order.
A provider returns `none` for unavailable data, including an unavailable frame or clock conversion. -/
abbrev Lookup (Sat : Type) {Frame Clock : Type} (frame : Frame) (clock : Clock) :=
  Sat → (emission : Instant clock) → (reception : Instant clock) →
    Option (SatelliteSample frame clock)

structure Observation (Sat : Type) {Clock : Type} (clock : Clock) where
  satellite : Sat
  emission : Instant clock
  pseudorangeMeters : ℝ

/-- One reception epoch and a finite family of observations. IDs may repeat. -/
structure Batch (Sat : Type) {Clock : Type} (clock : Clock) (n : Nat) where
  reception : Instant clock
  observations : Fin n → Observation Sat clock

/-- SI speed of light in metres per second. -/
def speedOfLight : ℝ := 299792458

def rangeMeters (receiver satellite : Position frame) : ℝ :=
  dist receiver.meters satellite.meters

/-- Ideal code pseudorange in metres. A fast receiver clock increases the result,
and a fast satellite clock decreases it. Use `Observation.predict?` to check provider data. -/
def pseudorangeMeters (receiver : ReceiverState frame clock)
    (sample : SatelliteSample frame clock) : ℝ :=
  rangeMeters receiver.position sample.position +
    speedOfLight * (receiver.bias.seconds - sample.bias.seconds)

/-- Apply the satellite clock correction to a code measurement, yielding range plus receiver bias. -/
def clockCorrectedMeters (measuredMeters : ℝ) (bias : ClockBias clock) : ℝ :=
  measuredMeters + speedOfLight * bias.seconds

/-- Row of the squared-difference system. The state is receiver position and clock bias
expressed in metres. The two code values have already been satellite-clock corrected. -/
def differenceRow (satellite reference : Position frame) (corrected referenceCorrected : ℝ)
    (state : Position frame × ℝ) : ℝ :=
  ⟪satellite.meters - reference.meters, state.1.meters⟫ -
    (corrected - referenceCorrected) * state.2

/-- Validate time order, health, and emission support for the returned sample. -/
def Observation.sample? (obs : Observation Sat clock) (lookup : Lookup Sat frame clock)
    (reception : Instant clock) : Option (SatelliteSample frame clock) := do
  let sample ← lookup obs.satellite obs.emission reception
  if obs.emission.seconds ≤ reception.seconds ∧ sample.healthy = true ∧
      sample.validFrom.seconds ≤ obs.emission.seconds ∧
      obs.emission.seconds < sample.validUntil.seconds then some sample else none

/-- Predict using the checked lookup at the given epochs. The measured code value is ignored. -/
def Observation.predict? (obs : Observation Sat clock) (lookup : Lookup Sat frame clock)
    (reception : Instant clock) (receiver : ReceiverState frame clock) : Option ℝ :=
  (obs.sample? lookup reception).map (GNSS.pseudorangeMeters receiver)

/-- Inverse satisfaction at the supplied epochs. Every observation must have a valid prediction
equal to its measured code. An empty batch imposes no constraints. -/
def Satisfies {n : Nat} (lookup : Lookup Sat frame clock) (batch : Batch Sat clock n)
    (receiver : ReceiverState frame clock) : Prop :=
  ∀ i, (batch.observations i).predict? lookup batch.reception receiver =
    some (batch.observations i).pseudorangeMeters

end

end Silmaril.Science.GNSS
