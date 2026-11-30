module

public import Silmaril.Science.GNSS.Defs
import Silmaril.Prelude.Geometry3.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Science.GNSS

open Silmaril.Science.GNSS

variable {Sat Frame Clock : Type} {frame : Frame} {clock : Clock}

theorem corrected_of_predict {obs : Observation Sat clock} {lookup : Lookup Sat frame clock}
    {reception : Instant clock} {receiver : ReceiverState frame clock}
    {sample : SatelliteSample frame clock}
    (available : obs.sample? lookup reception = some sample)
    (fits : obs.predict? lookup reception receiver = some obs.pseudorangeMeters) :
    clockCorrectedMeters obs.pseudorangeMeters sample.bias =
      rangeMeters receiver.position sample.position + speedOfLight * receiver.bias.seconds := by
  have measured : pseudorangeMeters receiver sample = obs.pseudorangeMeters := by
    simpa [Observation.predict?, available] using fits
  rw [← measured]
  unfold clockCorrectedMeters pseudorangeMeters
  ring

theorem corrected_difference {receiver satellite reference : Position frame}
    {bias corrected referenceCorrected : ℝ}
    (first : corrected = rangeMeters receiver satellite + bias)
    (second : referenceCorrected = rangeMeters receiver reference + bias) :
    corrected - referenceCorrected =
      rangeMeters receiver satellite - rangeMeters receiver reference := by
  rw [first, second, add_sub_add_right_eq_sub]

theorem squared_difference {receiver satellite reference : Position frame}
    {bias corrected referenceCorrected : ℝ}
    (first : corrected = rangeMeters receiver satellite + bias)
    (second : referenceCorrected = rangeMeters receiver reference + bias) :
    2 * differenceRow satellite reference corrected referenceCorrected (receiver, bias) =
      Geometry3.norm satellite.meters ^ 2 - Geometry3.norm reference.meters ^ 2 -
        (corrected ^ 2 - referenceCorrected ^ 2) := by
  have firstRange : corrected - bias = rangeMeters receiver satellite := by
    rw [first, add_sub_cancel_right]
  have secondRange : referenceCorrected - bias = rangeMeters receiver reference := by
    rw [second, add_sub_cancel_right]
  have sq (s : Position frame) :
      rangeMeters receiver s ^ 2 =
        Geometry3.norm receiver.meters ^ 2 - 2 * Vec3.dot s.meters receiver.meters +
          Geometry3.norm s.meters ^ 2 := by
    simpa only [rangeMeters, Geometry3.distance_eq_dist, dist_eq_norm, Geometry3.norm_eq_norm,
      Geometry3.dot_eq_inner, real_inner_comm (Geometry3.toEuclidean receiver.meters)
        (Geometry3.toEuclidean s.meters)] using
      norm_sub_sq_real (Geometry3.toEuclidean receiver.meters) (Geometry3.toEuclidean s.meters)
  have firstSq := (congrArg (fun x : ℝ => x ^ 2) firstRange).trans (sq satellite)
  have secondSq := (congrArg (fun x : ℝ => x ^ 2) secondRange).trans (sq reference)
  simp only [differenceRow, Vec3.dot, sub_dotProduct]
  linarith only [firstSq, secondSq]

theorem receiver_eq_of_injective {n : Nat} {lookup : Lookup Sat frame clock}
    {batch : Batch Sat clock n} {receiver receiver' : ReceiverState frame clock}
    (reference : Fin n) (samples : Fin n → SatelliteSample frame clock)
    (available : ∀ i, (batch.observations i).sample? lookup batch.reception = some (samples i))
    (rank : Function.Injective fun state i =>
      differenceRow (samples i).position (samples reference).position
        (clockCorrectedMeters (batch.observations i).pseudorangeMeters (samples i).bias)
        (clockCorrectedMeters (batch.observations reference).pseudorangeMeters
          (samples reference).bias) state)
    (fits : Satisfies lookup batch receiver) (fits' : Satisfies lookup batch receiver') :
    receiver = receiver' := by
  have equalState : (receiver.position, speedOfLight * receiver.bias.seconds) =
      (receiver'.position, speedOfLight * receiver'.bias.seconds) := by
    apply rank
    funext i
    have row := squared_difference (corrected_of_predict (available i) (fits i))
      (corrected_of_predict (available reference) (fits reference))
    have row' := squared_difference (corrected_of_predict (available i) (fits' i))
      (corrected_of_predict (available reference) (fits' reference))
    linarith only [row, row']
  have position := congrArg Prod.fst equalState
  have speedNe : speedOfLight ≠ 0 := by norm_num [speedOfLight]
  have seconds := mul_left_cancel₀ speedNe (congrArg Prod.snd equalState)
  obtain ⟨position₁, ⟨bias₁⟩⟩ := receiver
  obtain ⟨position₂, ⟨bias₂⟩⟩ := receiver'
  change position₁ = position₂ at position
  change bias₁ = bias₂ at seconds
  cases position
  cases seconds
  rfl

theorem abs_pseudorange_sub_le (receiver receiver' : ReceiverState frame clock)
    (sample sample' : SatelliteSample frame clock) :
    |pseudorangeMeters receiver sample - pseudorangeMeters receiver' sample'| ≤
      rangeMeters receiver.position receiver'.position + rangeMeters sample.position sample'.position +
        speedOfLight * |(receiver.bias.seconds - sample.bias.seconds) -
          (receiver'.bias.seconds - sample'.bias.seconds)| := by
  have distanceBound := Geometry3.abs_distance_sub_le receiver.position.meters sample.position.meters
    receiver'.position.meters sample'.position.meters
  let delta := rangeMeters receiver.position sample.position -
    rangeMeters receiver'.position sample'.position
  let clockDelta := (receiver.bias.seconds - sample.bias.seconds) -
    (receiver'.bias.seconds - sample'.bias.seconds)
  have split : pseudorangeMeters receiver sample - pseudorangeMeters receiver' sample' =
      delta + speedOfLight * clockDelta := by
    unfold pseudorangeMeters delta clockDelta
    ring
  have speedNonneg : 0 ≤ speedOfLight := by norm_num [speedOfLight]
  rw [split]
  calc
    |delta + speedOfLight * clockDelta| ≤ |delta| + |speedOfLight * clockDelta| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg speedNonneg]
      exact add_le_add distanceBound le_rfl

theorem abs_residual_sub_le (measured measured' : ℝ) (receiver receiver' : ReceiverState frame clock)
    (sample sample' : SatelliteSample frame clock) :
    |(measured - pseudorangeMeters receiver sample) -
      (measured' - pseudorangeMeters receiver' sample')| ≤
      |measured - measured'| +
        (rangeMeters receiver.position receiver'.position + rangeMeters sample.position sample'.position +
          speedOfLight * |(receiver.bias.seconds - sample.bias.seconds) -
            (receiver'.bias.seconds - sample'.bias.seconds)|) := by
  let delta := pseudorangeMeters receiver sample - pseudorangeMeters receiver' sample'
  have split : (measured - pseudorangeMeters receiver sample) -
      (measured' - pseudorangeMeters receiver' sample') = measured - measured' - delta := by
    unfold delta
    ring
  rw [split]
  calc
    |measured - measured' - delta| ≤ |measured - measured'| + |delta| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (measured - measured') 0 delta
    _ ≤ _ := add_le_add le_rfl (abs_pseudorange_sub_le receiver receiver' sample sample')

end Silmaril.Proofs.Science.GNSS
