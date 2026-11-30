module

public import Silmaril.Science.GNSS.Fix.Bounds.Defs
import Silmaril.Prelude.Geometry3.Thms
import Mathlib.Algebra.Order.Ring.Abs

namespace Silmaril.Proofs.Science.GNSS.Fix

open Silmaril.Science.GNSS.Fix
open Silmaril.Science.GNSS (Instant)
open Silmaril.Geometry3 (distance)

variable {Frame Clock : Type} {frame : Frame} {clock : Clock}

private theorem time_triangle {a b c : Instant clock} {ab bc : ℝ}
    (h₁ : TimeWithin a b ab) (h₂ : TimeWithin b c bc) : TimeWithin a c (ab + bc) := by
  unfold TimeWithin at *
  rw [← sub_add_sub_cancel a.seconds b.seconds c.seconds]
  exact (abs_add_le ..).trans (add_le_add h₁ h₂)

public theorem readings_within {first second truth : MetricFix frame clock} {a b : Allowance}
    (ha : first.Within truth a) (hb : second.Within truth b) :
    first.Within second ⟨a.positionMeters + b.positionMeters, a.timeSeconds + b.timeSeconds⟩ := by
  refine ⟨?_, time_triangle ha.2 ?_⟩
  · have hb' := hb.1
    change distance second.position.meters truth.position.meters ≤ b.positionMeters at hb'
    simp only [distance, dist_comm (Silmaril.Geometry3.toEuclidean second.position.meters)] at hb'
    exact (Silmaril.Geometry3.distance_triangle _ truth.position.meters _).trans
      (add_le_add ha.1 hb')
  · unfold TimeWithin at *
    rw [abs_sub_comm]
    exact hb.2

public theorem pulse_time_within (pulse : PulseCapture clock) {alignment capture : ℝ}
    (ha : pulse.Aligned alignment) (hc : pulse.CapturedWithin capture) :
    TimeWithin pulse.captured pulse.epoch (capture + alignment) :=
  time_triangle hc ha

end Silmaril.Proofs.Science.GNSS.Fix
