module

public import Silmaril.Science.Astronomy.Noon.Civil.Defs
import Silmaril.Science.Astronomy.Noon.Thms
import Silmaril.Proofs.Science.Astronomy.Noon.Civil

/-! # Coverage and error guarantees for the civil-noon adapter -/

public section

namespace Silmaril.Science.Astronomy.Noon.Civil

open Silmaril.Numeric TimeZone TimeScale

/-- The generic candidate set contains exactly the forward preimages in the
    named zone's support, expressed in real seconds. -/
theorem mem_candidateSet_iff {zone : NamedZone} {wall : WallTime} {complete : Prop}
    {c : CivilCandidate (nanosecondsToSeconds wall.ticks)} :
    c ∈ (candidateSet wall (zone.resolveLocal wall) complete).candidates ↔
      ∃ stamp : UnixTime, zone.Supports stamp ∧ zone.toLocal? stamp = some wall ∧ candidate wall stamp = c :=
  Proofs.Science.Astronomy.Noon.Civil.mem_candidateSet_iff

theorem referenceAt_toTAI {utc : UTCData} {stamp : UnixTime} {reference : TAIReference}
    (h : referenceAt? utc stamp = some reference) :
    utc.toTAIOfTicks? stamp = some (reference.toTAI (nanosecondsToSeconds stamp.ticks)) :=
  Proofs.Science.Astronomy.Noon.Civil.referenceAt_toTAI h

theorem TAIReference.toTAI_sub (reference : TAIReference) (a b : ℝ) :
    (reference.toTAI a).seconds - (reference.toTAI b).seconds = a - b :=
  add_sub_add_right_eq_sub a b _

/-- At a UTC-supported epoch with the anchor's TAI−UTC offset, the correction
    agrees with DUT1, including missing Earth-orientation samples. -/
theorem TAIReference.ut1Correction_eq_dut1 (reference : TAIReference) (utc : UTCData) (eop : EarthOrientation)
    (t : ℝ) {offset : ℤ} (hutc : utc.taiMinusUTC? (reference.toTAI t) = some offset)
    (hshift : reference.taiMinusReference = (offset : ℝ)) :
    reference.ut1Correction? eop t = eop.dut1? utc (reference.toTAI t) :=
  Proofs.Science.Astronomy.Noon.Civil.ut1Correction_eq_dut1 reference utc eop t hutc hshift

/-- Transfer a same-instant UT1−TAI error bound in seconds to the correction
    on the translated TAI coordinate. `actual` is the UT1 reading at `t`. -/
theorem TAIReference.ut1Correction_error_le {reference : TAIReference} {eop : EarthOrientation}
    {t ε : ℝ} {offset : Sourced ℝ} {actual : UT1}
    (hoffset : eop.at? (reference.toTAI t) = some offset)
    (hε : |offset.value - (actual.seconds - (reference.toTAI t).seconds)| ≤ ε) :
    ∃ correction, reference.ut1Correction? eop t = some correction ∧
      |correction.value - (actual.seconds - t)| ≤ ε :=
  Proofs.Science.Astronomy.Noon.Civil.ut1Correction_error_le hoffset hε

theorem TAIReference.solarSample_eq_some_iff {reference : TAIReference} {eop : EarthOrientation}
    {profile : EOTProfile} {t : ℝ} {s : SolarSample} :
    reference.solarSample? eop profile t = some s ↔ reference.toTAI t ∈ profile.support ∧
      reference.ut1Correction? eop t = some s.ut1Correction ∧ s.eotSeconds = profile.seconds (reference.toTAI t) :=
  Proofs.Science.Astronomy.Noon.Civil.solarSample_eq_some_iff

theorem TAIReference.solarSample_eot_bound {reference : TAIReference} {eop : EarthOrientation}
    {profile : EOTProfile} {t : ℝ} {s : SolarSample}
    (h : reference.solarSample? eop profile t = some s) : |s.eotSeconds| ≤ profile.bound := by
  obtain ⟨hs, _, he⟩ := solarSample_eq_some_iff.mp h
  exact he.symm ▸ profile.abs_le _ hs

/-- Use a bounded EOT profile at an independently supplied event. The remaining
    hypotheses bound mismatch, Earth orientation and phase residual there. -/
theorem signedDifference_abs_le_of_sample {reference : TAIReference} {eop : EarthOrientation}
    {profile : EOTProfile} {event : ℝ} {s : SolarSample}
    (h : reference.solarSample? eop profile event = some s)
    (day : DayAssociation) (civil : CivilCandidate day.civilTarget) {m u r : ℝ}
    (hm : |day.mismatch civil.offset| ≤ m) (hu : |s.ut1Correction.value| ≤ u)
    (hr : |s.model.residual day event| ≤ r) :
    |signedDifference civil event| ≤ m + u + profile.bound + r :=
  Noon.signedDifference_abs_le day civil s.model event m u _ r hm hu (TAIReference.solarSample_eot_bound h) hr

end Silmaril.Science.Astronomy.Noon.Civil
