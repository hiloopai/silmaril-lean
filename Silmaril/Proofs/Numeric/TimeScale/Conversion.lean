module

public import Silmaril.Numeric.TimeScale.Defs
import Silmaril.Numeric.UnixClock.Thms

public section

namespace Silmaril.Proofs.Numeric.TimeScale

open Silmaril.Numeric.TimeScale
open Silmaril.Numeric

theorem utcToTAI_eq_some_iff (data : UTCData) {label : UnixClock.CivilLabel} {t : TAI} :
    data.toTAI? label = some t ↔
      data.window.Contains t ∧ data.schedule.toTAI? label = some t.seconds := by
  change Option.bind (data.schedule.toTAI? label) _ = some t ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨s, hs, h⟩
    change (if data.window.Contains (⟨s⟩ : TAI) then some ⟨s⟩ else none) = some t at h
    split at h
    · have heq := Option.some.inj h
      subst t
      exact ⟨‹_›, hs⟩
    · contradiction
  · rintro ⟨hw, hs⟩
    exact ⟨t.seconds, hs, by simp [hw]⟩

theorem utc_roundtrip (data : UTCData) {label : UnixClock.CivilLabel} {t : TAI} :
    data.toTAI? label = some t ↔ data.ofTAI? t = some label := by
  rw [utcToTAI_eq_some_iff]
  by_cases h : data.window.Contains t
  · simp only [UTCData.ofTAI?, h, ite_true, true_and, Option.some.injEq]
    exact ⟨data.schedule.ofTAI_toTAI, fun hlabel =>
      hlabel ▸ data.schedule.toTAI_ofTAI t.seconds⟩
  · simp [UTCData.ofTAI?, h]

theorem ut1_error_le (data : EarthOrientation) {t : TAI} {offset : Sourced ℝ}
    {reading : Sourced UT1} {reference : UT1} {ε : ℝ}
    (hoffset : data.at? t = some offset) (hreading : data.ut1? t = some reading)
    (hε : |offset.value - (reference.seconds - t.seconds)| ≤ ε) :
    |reading.value.seconds - reference.seconds| ≤ ε := by
  simp only [EarthOrientation.ut1?, hoffset, Option.map_some, Option.some.injEq] at hreading
  subst reading
  change |t.seconds + offset.value - reference.seconds| ≤ ε
  rwa [add_comm, ← sub_sub_eq_add_sub]

end Silmaril.Proofs.Numeric.TimeScale
