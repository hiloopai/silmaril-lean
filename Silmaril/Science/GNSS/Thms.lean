module

public import Silmaril.Science.GNSS.Defs
import Silmaril.Proofs.Science.GNSS.Receiver

@[expose] public section

namespace Silmaril.Science.GNSS

variable {Sat Frame Clock : Type} {frame : Frame} {clock : Clock}

/-- A checked exact observation yields geometric range plus the common receiver bias
after adding the satellite clock correction. -/
theorem corrected_of_predict {obs : Observation Sat clock} {lookup : Lookup Sat frame clock}
    {reception : Instant clock} {receiver : ReceiverState frame clock}
    {sample : SatelliteSample frame clock}
    (available : obs.sample? lookup reception = some sample)
    (fits : obs.predict? lookup reception receiver = some obs.pseudorangeMeters) :
    clockCorrectedMeters obs.pseudorangeMeters sample.bias =
      rangeMeters receiver.position sample.position + speedOfLight * receiver.bias.seconds :=
  Proofs.Science.GNSS.corrected_of_predict available fits

/-- Differencing two corrected observations at the same receiver state cancels its bias. -/
theorem corrected_difference {receiver satellite reference : Position frame}
    {bias corrected referenceCorrected : ℝ}
    (first : corrected = rangeMeters receiver satellite + bias)
    (second : referenceCorrected = rangeMeters receiver reference + bias) :
    corrected - referenceCorrected =
      rangeMeters receiver satellite - rangeMeters receiver reference :=
  Proofs.Science.GNSS.corrected_difference first second

/-- Every exact solution satisfies an inhomogeneous linear equation for each satellite
and reference pair. The bias argument is in metres. -/
theorem squared_difference {receiver satellite reference : Position frame}
    {bias corrected referenceCorrected : ℝ}
    (first : corrected = rangeMeters receiver satellite + bias)
    (second : referenceCorrected = rangeMeters receiver reference + bias) :
    2 * differenceRow satellite reference corrected referenceCorrected (receiver, bias) =
      Geometry3.norm satellite.meters ^ 2 - Geometry3.norm reference.meters ^ 2 -
        (corrected ^ 2 - referenceCorrected ^ 2) :=
  Proofs.Science.GNSS.squared_difference first second

/-- A fixed batch has at most one exact receiver state if the squared-difference rows
separate position and receiver bias. This is an explicit full-column-rank hypothesis. -/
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
    receiver = receiver' :=
  Proofs.Science.GNSS.receiver_eq_of_injective reference samples available rank fits fits'

/-- The change in prediction is bounded by the two position displacements and the
change in the relative clock bias, converted to metres. -/
theorem abs_pseudorange_sub_le (receiver receiver' : ReceiverState frame clock)
    (sample sample' : SatelliteSample frame clock) :
    |pseudorangeMeters receiver sample - pseudorangeMeters receiver' sample'| ≤
      rangeMeters receiver.position receiver'.position + rangeMeters sample.position sample'.position +
        speedOfLight * |(receiver.bias.seconds - sample.bias.seconds) -
          (receiver'.bias.seconds - sample'.bias.seconds)| :=
  Proofs.Science.GNSS.abs_pseudorange_sub_le receiver receiver' sample sample'

/-- Comparing two measurement-minus-prediction residuals adds the measurement error term. -/
theorem abs_residual_sub_le (measured measured' : ℝ) (receiver receiver' : ReceiverState frame clock)
    (sample sample' : SatelliteSample frame clock) :
    |(measured - pseudorangeMeters receiver sample) -
      (measured' - pseudorangeMeters receiver' sample')| ≤
      |measured - measured'| +
        (rangeMeters receiver.position receiver'.position + rangeMeters sample.position sample'.position +
          speedOfLight * |(receiver.bias.seconds - sample.bias.seconds) -
            (receiver'.bias.seconds - sample'.bias.seconds)|) :=
  Proofs.Science.GNSS.abs_residual_sub_le measured measured' receiver receiver' sample sample'

end Silmaril.Science.GNSS
