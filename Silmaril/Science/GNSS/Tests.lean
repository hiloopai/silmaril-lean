module

import Silmaril.Science.GNSS.Thms
import Silmaril.Prelude.Geometry3.Thms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Regression cases for the single-epoch receiver contract. -/

namespace Silmaril.Science.GNSS

noncomputable section

private inductive Frame where
  | inertial | earthFixed

private inductive Clock where
  | gps | tai

private def receiver : ReceiverState Frame.inertial Clock.gps :=
  ⟨⟨0⟩, ⟨2⟩⟩

private def sample (meters bias : ℝ) : SatelliteSample Frame.inertial Clock.gps :=
  ⟨⟨Geometry3.ofEuclidean (EuclideanSpace.single 0 meters)⟩, ⟨bias⟩, true, ⟨4⟩, ⟨6⟩⟩

example (coordinates : Vec3 ℝ) : (⟨coordinates⟩ : Position Frame.inertial).meters = coordinates :=
  rfl

private theorem axis_distance (meters : ℝ) :
    Geometry3.distance 0 (Geometry3.ofEuclidean (EuclideanSpace.single 0 meters)) = |meters| := by
  have zero : Geometry3.toEuclidean 0 = 0 := map_zero Geometry3.euclideanEquiv
  simp only [Geometry3.distance, zero, Geometry3.toEuclidean_ofEuclidean, dist_zero_left,
    EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

private def lookup : Lookup Bool Frame.inertial Clock.gps := fun satellite emission reception =>
  if emission.seconds = 4 ∧ reception.seconds = 8 then
    some (if satellite then sample 4 0 else sample 3 1)
  else none

private def batch : Batch Bool Clock.gps 2 :=
  ⟨⟨8⟩, fun i =>
    if i = 0 then ⟨false, ⟨4⟩, 3 + speedOfLight⟩ else ⟨true, ⟨4⟩, 4 + 2 * speedOfLight⟩⟩

-- Distinct nonzero ranges, positive receiver bias, and different satellite biases.
private theorem fits : Satisfies lookup batch receiver := by
  intro i
  fin_cases i <;>
    norm_num [batch, Observation.predict?, Observation.sample?, lookup, pseudorangeMeters,
      receiver, sample, rangeMeters, axis_distance, speedOfLight]

example : clockCorrectedMeters (batch.observations 0).pseudorangeMeters (sample 3 1).bias -
    clockCorrectedMeters (batch.observations 1).pseudorangeMeters (sample 4 0).bias = -1 := by
  have first := corrected_of_predict (sample := sample 3 1) (fits := fits 0) (by
    norm_num [batch, Observation.sample?, lookup, sample])
  have second := corrected_of_predict (sample := sample 4 0) (fits := fits 1) (by
    norm_num [batch, Observation.sample?, lookup, sample])
  rw [corrected_difference first second]
  norm_num [receiver, sample, rangeMeters, axis_distance]

example : ¬ Satisfies (frame := Frame.inertial) (fun _ _ _ => none) batch receiver := by
  intro h
  have missing := h 0
  simp [Observation.predict?, Observation.sample?] at missing

example : (batch.observations 0).predict?
    (fun _ _ _ => some { sample 3 1 with healthy := false }) batch.reception receiver = none := by
  norm_num [batch, Observation.predict?, Observation.sample?, sample]

-- Emission at the upper endpoint is outside the valid interval.
example : (Observation.mk false (⟨6⟩ : Instant Clock.gps) 0).predict?
    (fun _ _ _ => some (sample 3 1)) batch.reception receiver = none := by
  norm_num [batch, Observation.predict?, Observation.sample?, sample]

example : (batch.observations 0).predict? (fun _ _ _ => some (sample 3 1)) ⟨3⟩ receiver = none := by
  norm_num [batch, Observation.predict?, Observation.sample?, sample]

-- A raw coordinate in another frame or clock cannot enter this forward model.
example (_wrong : SatelliteSample Frame.earthFixed Clock.gps) : True := by
  fail_if_success have _prediction := pseudorangeMeters receiver _wrong
  trivial

example (_wrong : Observation Bool Clock.tai) : True := by
  fail_if_success have _prediction := _wrong.predict? lookup batch.reception receiver
  trivial

end

end Silmaril.Science.GNSS
