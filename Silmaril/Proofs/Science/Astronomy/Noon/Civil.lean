module

public import Silmaril.Science.Astronomy.Noon.Civil.Defs
import Silmaril.Numeric.TimeScale.Thms
import Silmaril.Numeric.TimeZone.Named.Thms
import Mathlib.Tactic.Ring

namespace Silmaril.Proofs.Science.Astronomy.Noon.Civil

open Silmaril.Science.Astronomy.Noon Silmaril.Science.Astronomy.Noon.Civil
open Silmaril.Numeric TimeZone TimeScale

public theorem mem_candidateSet_iff {zone : NamedZone} {wall : WallTime} {complete : Prop}
    {c : CivilCandidate (nanosecondsToSeconds wall.ticks)} :
    c ∈ (candidateSet wall (zone.resolveLocal wall) complete).candidates ↔
      ∃ stamp : UnixTime, zone.Supports stamp ∧ zone.toLocal? stamp = some wall ∧ candidate wall stamp = c := by
  change (∃ stamp, stamp ∈ (zone.resolveLocal wall).candidates ∧ candidate wall stamp = c) ↔ _
  have hwall : wall.denote = wall := by
    cases wall
    simp [Timestamp.Ticks.denote, Timestamp.TickUnit.nanosecondsPerTick]
  simp only [NamedZone.mem_resolveLocal_iff, hwall, and_assoc]

public theorem referenceAt_toTAI {utc : UTCData} {stamp : UnixTime} {reference : TAIReference}
    (h : referenceAt? utc stamp = some reference) :
    utc.toTAIOfTicks? stamp = some (reference.toTAI (nanosecondsToSeconds stamp.ticks)) := by
  cases ht : utc.toTAIOfTicks? stamp with
  | none => simp [referenceAt?, ht] at h
  | some tai =>
    simp only [referenceAt?, ht, Option.map_some, Option.some.injEq] at h
    rw [← h]
    simp [TAIReference.toTAI, add_comm (nanosecondsToSeconds stamp.ticks), sub_add_cancel]

public theorem ut1Correction_eq_dut1 (reference : TAIReference) (utc : UTCData) (eop : EarthOrientation)
    (t : ℝ) {offset : ℤ} (hutc : utc.taiMinusUTC? (reference.toTAI t) = some offset)
    (hshift : reference.taiMinusReference = (offset : ℝ)) :
    reference.ut1Correction? eop t = eop.dut1? utc (reference.toTAI t) := by
  unfold TAIReference.ut1Correction? EarthOrientation.ut1? EarthOrientation.dut1?
  rw [hutc]
  cases eop.at? (reference.toTAI t) with
  | none => rfl
  | some reading =>
    change some (reading.map fun u => t + reference.taiMinusReference + u - t) =
      some (reading.map fun u => u + (offset : ℝ))
    have hf : (fun u : ℝ => t + reference.taiMinusReference + u - t) =
        fun u => u + (offset : ℝ) := by
      funext u
      rw [hshift]
      ring
    rw [hf]

public theorem ut1Correction_error_le {reference : TAIReference} {eop : EarthOrientation}
    {t ε : ℝ} {offset : Sourced ℝ} {actual : UT1}
    (hoffset : eop.at? (reference.toTAI t) = some offset)
    (hε : |offset.value - (actual.seconds - (reference.toTAI t).seconds)| ≤ ε) :
    ∃ correction, reference.ut1Correction? eop t = some correction ∧
      |correction.value - (actual.seconds - t)| ≤ ε := by
  let reading : Sourced UT1 := offset.map fun u => ⟨(reference.toTAI t).seconds + u⟩
  have hreading : eop.ut1? (reference.toTAI t) = some reading := by
    simp [EarthOrientation.ut1?, hoffset, reading]
  refine ⟨reading.map (fun u => u.seconds - t), ?_, ?_⟩
  · simp [TAIReference.ut1Correction?, hreading]
  · change |(reading.value.seconds - t) - (actual.seconds - t)| ≤ ε
    rw [sub_sub_sub_cancel_right]
    exact eop.ut1_error_le hoffset hreading hε

public theorem solarSample_eq_some_iff {reference : TAIReference} {eop : EarthOrientation}
    {profile : EOTProfile} {t : ℝ} {s : SolarSample} :
    reference.solarSample? eop profile t = some s ↔ reference.toTAI t ∈ profile.support ∧
      reference.ut1Correction? eop t = some s.ut1Correction ∧ s.eotSeconds = profile.seconds (reference.toTAI t) := by
  unfold TAIReference.solarSample?
  split
  · rename_i hs
    cases reference.ut1Correction? eop t <;> cases s <;> simp [hs, eq_comm]
  · simp_all

end Silmaril.Proofs.Science.Astronomy.Noon.Civil
