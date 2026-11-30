module

public import Silmaril.Numeric.GNSS.Defs
import Silmaril.Proofs.Numeric.GNSS.Week
import Silmaril.Proofs.Numeric.GNSS.GLONASS

/-! # Exact coordinate round trips and checked decoded fields -/

public section

namespace Silmaril.Numeric.GNSS

open TimeScale (GPS TAI taiGPS gpsEpochTAI)

@[simp] theorem WeekTime.seconds_ofSeconds (axis : Axis) (s : ℝ) :
    (ofSeconds axis s).seconds = s := add_sub_cancel _ _

@[simp] theorem WeekTime.ofSeconds_seconds {axis : Axis} (tag : WeekTime axis) :
    ofSeconds axis tag.seconds = tag :=
  Proofs.Numeric.GNSS.ofSeconds_seconds tag

@[simp] theorem WeekTime.toTAI_ofTAI (axis : Axis) (t : TAI) :
    (ofTAI axis t).toTAI = t :=
  Proofs.Numeric.GNSS.toTAI_ofTAI axis t

@[simp] theorem WeekTime.ofTAI_toTAI {axis : Axis} (tag : WeekTime axis) :
    ofTAI axis tag.toTAI = tag :=
  Proofs.Numeric.GNSS.ofTAI_toTAI tag

@[simp] theorem WeekTime.toGPS_ofGPS (axis : Axis) (g : GPS) :
    (ofGPS axis g).toGPS = g := by simp [ofGPS, toGPS]

@[simp] theorem WeekTime.ofGPS_toGPS {axis : Axis} (tag : WeekTime axis) :
    ofGPS axis tag.toGPS = tag := by simp [ofGPS, toGPS]

/-- Shift epoch-relative coordinates by the nominal difference of the origins on TAI. -/
theorem WeekTime.ofGPS_seconds (axis : Axis) (g : GPS) :
    (ofGPS axis g).seconds = g.seconds - (axis.epochTAI.seconds - gpsEpochTAI.seconds) :=
  Proofs.Numeric.GNSS.ofGPS_seconds axis g

@[simp] theorem WeekResidue.encode_value (field : WeekField) (week : Int) :
    ((encode field week).value : Int) = week % (field.modulus : Int) :=
  Proofs.Numeric.GNSS.encode_value field week

/-- The result exhausts the caller's era and identifies the earliest two weeks in ambiguous eras. -/
theorem WeekResidue.lift_spec {field : WeekField} (r : WeekResidue field) (era : WeekEra field.axis) :
    match r.lift era with
    | .none => ∀ week, ¬ r.Matches era week
    | .unique week => r.Matches era week ∧ ∀ other, r.Matches era other → other = week
    | .ambiguous first second =>
        r.Matches era first ∧ r.Matches era second ∧ first < second ∧
        ∀ week, r.Matches era week → week = first ∨ second ≤ week :=
  Proofs.Numeric.GNSS.lift_spec r era

theorem WeekResidue.lift_unique_iff {field : WeekField} (r : WeekResidue field)
    (era : WeekEra field.axis) (week : Int) : r.lift era = .unique week ↔
      r.Matches era week ∧ ∀ other, r.Matches era other → other = week :=
  Proofs.Numeric.GNSS.lift_unique_iff r era week

/-- Any interval at most one modulus wide contains at most one week of a given residue. -/
theorem WeekResidue.matches_unique_of_width {field : WeekField} (r : WeekResidue field)
    {era : WeekEra field.axis} (hwidth : era.stop - era.start ≤ (field.modulus : Int))
    {a b : Int} (ha : r.Matches era a) (hb : r.Matches era b) : a = b :=
  Proofs.Numeric.GNSS.matches_unique_of_width r hwidth ha hb

/-- Encoding and lifting in a sufficiently short caller era recovers the original week. -/
theorem WeekResidue.lift_encode_of_width (field : WeekField) {era : WeekEra field.axis} {week : Int}
    (hwidth : era.stop - era.start ≤ (field.modulus : Int)) (hweek : era.contains week) :
    (encode field week).lift era = .unique week :=
  (lift_unique_iff _ _ _).mpr
    ⟨⟨hweek, (encode_value field week).symm⟩, fun _ h =>
      matches_unique_of_width _ hwidth h ⟨hweek, (encode_value field week).symm⟩⟩

@[simp] theorem TOWCount.ofSeconds_seconds {field : TOWField} (count : TOWCount field) :
    ofSeconds? field count.seconds = some count :=
  Proofs.Numeric.GNSS.tow_ofSeconds_seconds count

theorem TOWCount.seconds_of_ofSeconds {field : TOWField} {seconds : Nat} {count : TOWCount field}
    (h : ofSeconds? field seconds = some count) : count.seconds = seconds :=
  Proofs.Numeric.GNSS.tow_seconds_of_ofSeconds h

@[simp] theorem B1CTOW.ofSeconds_seconds (tow : B1CTOW) : ofSeconds? tow.seconds = some tow :=
  Proofs.Numeric.GNSS.b1c_ofSeconds_seconds tow

theorem B1CTOW.seconds_of_ofSeconds {seconds : Nat} {tow : B1CTOW}
    (h : ofSeconds? seconds = some tow) : tow.seconds = seconds :=
  Proofs.Numeric.GNSS.b1c_seconds_of_ofSeconds h

theorem GLONASS.DayLabel.roundtrip (schedule : UnixClock.Schedule) {label : GLONASS.DayLabel}
    {t : TAI} : label.toTAI? schedule = some t ↔ ofTAI schedule t = label :=
  Proofs.Numeric.GNSS.glonass_roundtrip schedule

end Silmaril.Numeric.GNSS
