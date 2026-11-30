module

import Silmaril.Science.GNSS.Fix.Thms
import Silmaril.Prelude.Geometry3.Thms
import Mathlib.Tactic.NormNum

namespace Silmaril.Science.GNSS.Fix

-- A synthetic receiver supplies a Cartesian fix in one surveyed frame. The
-- capture counter has already been calibrated to one continuous seconds axis.
private inductive Frame where | surveyed
private inductive Clock where | reference

private abbrev Surveyed := GNSS.Position Frame.surveyed
private abbrev Spatial := SpatialReference Unit Frame
private abbrev Temporal := TimeReference Unit Clock Unit
private abbrev Report := PartialFix Surveyed Spatial Int Temporal

private structure Raw where
  position : Option Surveyed
  captured : Int
  associated : Bool

private def backend (input : Except Unit Raw) :
    Backend Id Unit Raw Surveyed Spatial Int Temporal where
  read := input
  validate := fun raw =>
    ⟨Available.ofOption (raw.position.map fun pos => ⟨pos, ⟨none, some .surveyed⟩⟩) .noFix,
      if raw.associated then .ok ⟨raw.captured, ⟨some (), some .reference, ()⟩⟩ else .error .missing⟩

example (input : Except Unit Raw) : (backend input).Sound
    (fun raw position => raw.position = some position.value)
    (fun raw time => raw.associated = true ∧ raw.captured = time.value) := by
  constructor
  · intro raw position h
    cases hp : raw.position with
    | none => simp [backend, hp, Available.ofOption] at h
    | some value =>
      simp [backend, hp, Available.ofOption] at h
      exact congrArg (fun reading : Referenced Surveyed Spatial => some reading.value) h
  · intro raw time h
    cases ha : raw.associated with
    | false => simp [backend, ha] at h
    | true =>
      simp [backend, ha] at h
      exact ⟨rfl, congrArg Referenced.value h⟩

private def origin : Surveyed := ⟨0⟩
private def reading : Report :=
  ⟨.ok ⟨origin, ⟨none, some .surveyed⟩⟩, .ok ⟨103, ⟨some (), some .reference, ()⟩⟩⟩

private def normalize (report : Report) : Available (MetricFix Frame.surveyed Clock.reference) :=
  report.normalize
    (fun pos => match pos.reference.frame with
      | some .surveyed => .ok pos.value
      | none => .error .unsupported)
    (fun time => match time.reference.epoch, time.reference.scale with
      | some (), some .reference => .ok ⟨time.value⟩
      | _, _ => .error .unsupported)

private def pulse : PulseCapture Clock.reference := ⟨⟨100⟩, ⟨101⟩, ⟨103⟩⟩

-- The epoch comes from a separate association. These concrete alignment and
-- capture allowances belong to the fixture, independently of advertised accuracy.
example :
    (backend (.ok ⟨some origin, 103, true⟩)).observe = .ok reading ∧
      normalize reading = .ok ⟨origin, pulse.captured⟩ ∧
      (⟨origin, pulse.captured⟩ : MetricFix Frame.surveyed Clock.reference).Within
        ⟨origin, pulse.epoch⟩ ⟨0, 3⟩ := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change Geometry3.distance origin.meters origin.meters ≤ 0
    simp [Geometry3.distance]
  · have alignment : pulse.Aligned 1 := by norm_num [PulseCapture.Aligned, TimeWithin, pulse]
    have capture : pulse.CapturedWithin 2 := by
      norm_num [PulseCapture.CapturedWithin, TimeWithin, pulse]
    have bound := pulse_time_within pulse alignment capture
    norm_num at bound
    exact bound

example : ((backend (.ok ⟨some origin, 103, false⟩)).observe.map
    (·.time)) = .ok (.error .missing) := rfl

example : (backend (.error ())).observe = .error () := rfl

end Silmaril.Science.GNSS.Fix
