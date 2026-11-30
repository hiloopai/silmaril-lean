module

public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
public import Silmaril.Numeric.TimeScale.Defs

/-! # Nominal GNSS week coordinates and decoded signal fields -/

@[expose] public section

namespace Silmaril.Numeric.GNSS

open TimeScale (GPS TAI taiGPS gpsEpochTAI)

/-- Nominal continuous SI-second axes, each measured from its own week-zero instant. -/
inductive Axis where
  | gps | galileo | beiDou | qzss
  deriving DecidableEq, Repr

noncomputable def Axis.epochTAI : Axis → TAI
  | .gps | .qzss => gpsEpochTAI
  | .galileo => ⟨935280019⟩
  | .beiDou => ⟨1136073633⟩

/-- A full signed week with an exact, normalized time of week in seconds. -/
@[ext] structure WeekTime (axis : Axis) where
  week : Int
  tow : ℝ
  tow_nonneg : 0 ≤ tow
  tow_lt_week : tow < 604800

noncomputable def WeekTime.seconds {axis : Axis} (tag : WeekTime axis) : ℝ :=
  (tag.week : ℝ) * 604800 + tag.tow

/-- The week is the floor of seconds divided by 604800, including before the epoch. -/
noncomputable def WeekTime.ofSeconds (axis : Axis) (seconds : ℝ) : WeekTime axis where
  week := Int.floor (seconds / 604800)
  tow := seconds - (Int.floor (seconds / 604800) : ℝ) * 604800
  tow_nonneg := sub_nonneg.mpr <| (le_div_iff₀ (by norm_num : (0 : ℝ) < 604800)).mp
    (Int.floor_le _)
  tow_lt_week := by
    have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 604800)).mp
      (Int.lt_floor_add_one (seconds / 604800))
    rwa [add_mul, one_mul, ← sub_lt_iff_lt_add'] at h

noncomputable def WeekTime.ofTAI (axis : Axis) (t : TAI) : WeekTime axis :=
  ofSeconds axis (t.seconds - axis.epochTAI.seconds)

noncomputable def WeekTime.toTAI {axis : Axis} (tag : WeekTime axis) : TAI :=
  ⟨tag.seconds + axis.epochTAI.seconds⟩

noncomputable def WeekTime.ofGPS (axis : Axis) (g : GPS) : WeekTime axis :=
  ofTAI axis (taiGPS.symm g)

noncomputable def WeekTime.toGPS {axis : Axis} (tag : WeekTime axis) : GPS :=
  taiGPS tag.toTAI

/-- A transmission week field, or the distinct Galileo GGTO reference week field. -/
inductive WeekField where
  | gpsLNAV | gpsCNAV | galileo | galileoGGTO | beiDouB1C | beiDouB2a | qzssLNAV
  deriving DecidableEq, Repr

def WeekField.axis : WeekField → Axis
  | .gpsLNAV | .gpsCNAV => .gps
  | .galileo | .galileoGGTO => .galileo
  | .beiDouB1C | .beiDouB2a => .beiDou
  | .qzssLNAV => .qzss

def WeekField.modulus : WeekField → Nat
  | .gpsLNAV | .qzssLNAV => 1024
  | .galileo => 4096
  | .galileoGGTO => 64
  | .gpsCNAV | .beiDouB1C | .beiDouB2a => 8192

theorem WeekField.modulus_pos (field : WeekField) : 0 < (field.modulus : Int) := by
  cases field <;> decide

/-- A field value in the effective range of its specified modulus. -/
def WeekResidue (field : WeekField) := Fin field.modulus
deriving DecidableEq, Repr

def WeekResidue.ofNat? (field : WeekField) (raw : Nat) : Option (WeekResidue field) :=
  if h : raw < field.modulus then some ⟨raw, h⟩ else none

def WeekResidue.value {field : WeekField} (residue : WeekResidue field) : Nat := residue.val

def WeekResidue.encode (field : WeekField) (week : Int) : WeekResidue field :=
  ⟨(week % (field.modulus : Int)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt field.modulus_pos))).mpr
      (Int.emod_lt_of_pos _ field.modulus_pos)⟩

/-- The caller's half-open interval of full weeks. An empty or reversed interval has no members. -/
structure WeekEra (axis : Axis) where
  start : Int
  stop : Int

def WeekEra.contains {axis : Axis} (era : WeekEra axis) (week : Int) : Prop :=
  era.start ≤ week ∧ week < era.stop

/-- The least matching week at or after the lower bound. -/
def WeekResidue.firstAtOrAfter {field : WeekField} (residue : WeekResidue field)
    (start : Int) : Int :=
  start + ((residue.value : Int) - start) % (field.modulus : Int)

def WeekResidue.Matches {field : WeekField} (residue : WeekResidue field)
    (era : WeekEra field.axis) (week : Int) : Prop :=
  era.contains week ∧ week % (field.modulus : Int) = (residue.value : Int)

inductive WeekLift where
  | none
  | unique (week : Int)
  | ambiguous (first second : Int)
  deriving DecidableEq, Repr

/-- Resolve against the caller's era. Ambiguity carries the first two matching weeks. -/
def WeekResidue.lift {field : WeekField} (residue : WeekResidue field)
    (era : WeekEra field.axis) : WeekLift :=
  let first := residue.firstAtOrAfter era.start
  let second := first + (field.modulus : Int)
  if era.stop ≤ first then .none
  else if era.stop ≤ second then .unique first
  else .ambiguous first second

/-- The ±31-week condition holds at broadcast. The caller supplies the full broadcast GST week. -/
def galileoGGTOEra (broadcastWeek : Int) : WeekEra .galileo :=
  ⟨broadcastWeek - 31, broadcastWeek + 32⟩

/-- Already isolated unsigned field values. The four all-ones values together mean unavailable. -/
structure GalileoGGTOFields where
  bias : Fin 65536
  drift : Fin 4096
  referenceHour : Fin 256
  referenceWeek : WeekResidue .galileoGGTO

def GalileoGGTOFields.referenceWeek? (fields : GalileoGGTOFields) :
    Option (WeekResidue .galileoGGTO) :=
  if fields.bias.val = 65535 && fields.drift.val = 4095 &&
      fields.referenceHour.val = 255 && fields.referenceWeek.value = 63 then none
  else some fields.referenceWeek

inductive BeiDouBGTOTarget where
  | unavailable | gps | galileo | glonass | reserved
  deriving DecidableEq, Repr

/-- Interpret the already isolated B1C BGTO system identifier. -/
def BeiDouBGTOTarget.ofId (id : Fin 8) : BeiDouBGTOTarget :=
  match id.val with
  | 0 => .unavailable
  | 1 => .gps
  | 2 => .galileo
  | 3 => .glonass
  | _ => .reserved

/-- The signal and reference event of a single TOW count. LNAV HOW counts tag the next subframe. -/
inductive TOWField where
  | gpsLNAVHOW | galileo | beiDouB2a | qzssLNAVHOW
  deriving DecidableEq, Repr

def TOWField.axis : TOWField → Axis
  | .gpsLNAVHOW => .gps
  | .galileo => .galileo
  | .beiDouB2a => .beiDou
  | .qzssLNAVHOW => .qzss

def TOWField.step : TOWField → Nat
  | .gpsLNAVHOW | .qzssLNAVHOW => 6
  | .galileo => 1
  | .beiDouB2a => 3

def TOWField.countsPerWeek : TOWField → Nat
  | .gpsLNAVHOW | .qzssLNAVHOW => 100800
  | .galileo => 604800
  | .beiDouB2a => 201600

def TOWCount (field : TOWField) := Fin field.countsPerWeek
deriving DecidableEq, Repr

def TOWCount.ofNat? (field : TOWField) (raw : Nat) : Option (TOWCount field) :=
  if h : raw < field.countsPerWeek then some ⟨raw, h⟩ else none

def TOWCount.seconds {field : TOWField} (count : TOWCount field) : Nat :=
  count.val * field.step

/-- Encode integral seconds only when they are on the field's grid and in range. -/
def TOWCount.ofSeconds? (field : TOWField) (seconds : Nat) : Option (TOWCount field) :=
  if seconds % field.step = 0 then ofNat? field (seconds / field.step) else none

theorem TOWCount.seconds_lt_week {field : TOWField} (count : TOWCount field) :
    count.seconds < 604800 := by
  have h := count.isLt
  cases field <;> simp [TOWField.countsPerWeek, TOWCount.seconds, TOWField.step] at h ⊢ <;> omega

/-- Embed a decoded count into exact time, given the full week of its reference event. -/
noncomputable def TOWCount.atWeek {field : TOWField} (count : TOWCount field) (week : Int) :
    WeekTime field.axis :=
  ⟨week, (count.seconds : ℝ), Nat.cast_nonneg _, Nat.cast_lt.mpr count.seconds_lt_week⟩

/-- GPS HOW is carried in the preceding subframe. Its zero count crosses to the next week.
    The argument is the full week of the subframe carrying HOW. -/
noncomputable def gpsHOWNextSubframe (how : TOWCount .gpsLNAVHOW) (containingWeek : Int) :
    WeekTime .gps :=
  how.atWeek (if how.val = 0 then containingWeek + 1 else containingWeek)

/-- QZSS LNAV uses the same next-subframe convention on its own axis. -/
noncomputable def qzssHOWNextSubframe (how : TOWCount .qzssLNAVHOW) (containingWeek : Int) :
    WeekTime .qzss :=
  how.atWeek (if how.val = 0 then containingWeek + 1 else containingWeek)

/-- Already decoded B-CNAV1 hour-of-week and 18-second counts within the hour. -/
structure B1CTOW where
  hourOfWeek : Fin 168
  secondOfHourCount : Fin 200
  deriving DecidableEq, Repr

def B1CTOW.seconds (tow : B1CTOW) : Nat :=
  tow.hourOfWeek.val * 3600 + tow.secondOfHourCount.val * 18

/-- Encode integral seconds on the B-CNAV1 time grid. -/
def B1CTOW.ofSeconds? (seconds : Nat) : Option B1CTOW :=
  if hHour : seconds / 3600 < 168 then
    if seconds % 18 = 0 then
      some ⟨⟨seconds / 3600, hHour⟩, ⟨seconds % 3600 / 18, by omega⟩⟩
    else none
  else none

theorem B1CTOW.seconds_lt_week (tow : B1CTOW) : tow.seconds < 604800 := by
  have := tow.hourOfWeek.isLt
  have := tow.secondOfHourCount.isLt
  unfold seconds
  omega

noncomputable def B1CTOW.atWeek (tow : B1CTOW) (week : Int) : WeekTime .beiDou :=
  ⟨week, (tow.seconds : ℝ), Nat.cast_nonneg _, Nat.cast_lt.mpr tow.seconds_lt_week⟩

namespace GLONASS

/-- A nominal UTC+03:00 label. A positive leap second has its own constructor
    for 02:59:60 plus a fractional part. -/
inductive DayTime where
  | ordinary (secondOfDay : ℝ)
  | leapSecond (fraction : ℝ)

structure DayLabel where
  /-- Signed Gregorian day relative to 1970-01-01. -/
  day : Int
  time : DayTime

noncomputable section

/-- Relabel a UTC day and second-of-day already validated by a UTC schedule. -/
def DayLabel.ofUTC (day : Int) (second : ℝ) : DayLabel :=
  if 86400 ≤ second then ⟨day + 1, .leapSecond (second - 86400)⟩
  else if 75600 ≤ second then ⟨day + 1, .ordinary (second - 75600)⟩
  else ⟨day, .ordinary (second + 10800)⟩

/-- Undo the nominal three-hour relabeling. Leap validity is checked by the schedule. -/
def DayLabel.toUTC? (label : DayLabel) : Option UnixClock.CivilLabel :=
  match label.time with
  | .ordinary second =>
    if 0 ≤ second ∧ second < 86400 then
      if second < 10800 then
        some ⟨Gregorian.CivilDate.ofEpochDay (label.day - 1), second + 75600⟩
      else some ⟨Gregorian.CivilDate.ofEpochDay label.day, second - 10800⟩
    else none
  | .leapSecond fraction =>
    if 0 ≤ fraction ∧ fraction < 1 then
      some ⟨Gregorian.CivilDate.ofEpochDay (label.day - 1), 86400 + fraction⟩
    else none

/-- Use the caller's step-UTC schedule for the nominal label. -/
def DayLabel.toTAI? (label : DayLabel) (schedule : UnixClock.Schedule) : Option TAI :=
  label.toUTC?.bind fun utc => (schedule.toTAI? utc).map TimeScale.Reading.mk

def DayLabel.ofTAI (schedule : UnixClock.Schedule) (t : TAI) : DayLabel :=
  ofUTC (schedule.dayAt t.seconds) (schedule.ofTAI t.seconds).secondOfDay

end

end GLONASS

end Silmaril.Numeric.GNSS
