module

public import Silmaril.Numeric.UnixClock.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Versioned leap adjustments and policy predicates

Transition days are Gregorian days from 1970-01-01, identified by the first
UTC midnight after the signed adjustment. Physical coordinates count SI seconds
from 1970-01-01 00:00:00 TAI, as in `UnixClock`.
-/

@[expose] public section

namespace Silmaril.Numeric.LeapAdjustment

open UnixClock Set

/-- A published table revision and a SHA-256 of the exact source bytes. -/
structure Source where
  revision : String
  url : String
  sha256 : String

/-- A finite signed schedule with a published validity window. The first day
    supplies the baseline. Every listed change has support on both sides of
    its midnight. The exclusive end day marks expiry. -/
structure History where
  source : Source
  schedule : Schedule
  firstDay : Int
  endDay : Int
  nonempty : firstDay < endDay
  transitions_interior : ∀ d ∈ schedule.transitions, firstDay < d ∧ d < endDay

namespace History

/-- Days whose UTC labels are covered by the table. -/
def supportsDay (h : History) (day : Int) : Prop :=
  h.firstDay ≤ day ∧ day < h.endDay

instance (h : History) (day : Int) : Decidable (h.supportsDay day) :=
  inferInstanceAs (Decidable (h.firstDay ≤ day ∧ day < h.endDay))

/-- Signed change at a covered UTC midnight. Zero means there is no change. -/
def adjustment? (h : History) (day : Int) : Option Int :=
  if h.supportsDay day then some (h.schedule.adjustment day) else none

/-- Inclusive physical endpoint, in TAI seconds. -/
def startTAI (h : History) : Int := h.schedule.midnight h.firstDay

/-- Exclusive physical endpoint, in TAI seconds. The table's final offset
    converts the nominal expiry midnight to this boundary. -/
def endTAI (h : History) : Int := h.schedule.midnight h.endDay

noncomputable section

/-- Supported physical instants `[startTAI, endTAI)`. -/
def domain (h : History) : Set ℝ := Ico (h.startTAI : ℝ) (h.endTAI : ℝ)

instance (h : History) (t : ℝ) : Decidable (t ∈ h.domain) :=
  inferInstanceAs (Decidable ((h.startTAI : ℝ) ≤ t ∧ t < (h.endTAI : ℝ)))

/-- Published TAI − UTC, guarded by the table's physical validity window. -/
def taiMinusUTC? (h : History) (t : ℝ) : Option Int :=
  if t ∈ h.domain then some (h.schedule.taiMinusUTC t) else none

/-- The supported right-edge Unix projection of a history. -/
def sharp (h : History) : Convention := h.schedule.sharpOn h.domain

/-- The supported smear of a history. Window shapes may extend beyond the
    support. The resulting convention is exposed only inside the support. -/
def smear (h : History) (ramps : h.schedule.Ramps) : Convention :=
  h.schedule.smearOn ramps h.domain

end
end History

/-- IERS data through Bulletin C 71 (2026-01-06), the latest bulletin as of
    2026-03-25, as preserved by IANA tzdata 2026a. The expiry is 2026-12-28.
    The signed rows agree with the existing UnixClock transcription. -/
def iersC71 : History where
  source :=
    ⟨"IERS Bulletin C 71 / IANA tzdata2026a leap-seconds.list",
      "https://raw.githubusercontent.com/eggert/tz/dd6be6d1558163517ec55c652efac70842c3b4cc/leap-seconds.list",
      "506e737d1a950148f0daed3c75a55ad497a0f2fa1a82661a361882dd8f4b2093"⟩
  schedule := iersSchedule
  firstDay := iersFirstDay
  endDay := 20815
  nonempty := by decide
  transitions_interior := by
    intro d hd
    simp [iersSchedule] at hd
    unfold iersFirstDay
    omega

/-- A later comparison snapshot, from IERS `Leap_Second.dat` through
    Bulletin C 72 (2026-07-06). The table expires on 2027-06-28. -/
def iersC72 : History where
  source :=
    ⟨"IERS Bulletin C 72 / Leap_Second.dat",
      "https://hpiers.obspm.fr/iers/bul/bulc/Leap_Second.dat",
      "6cb6f5d4b819f2e568e25db4b0b26d89dedf031fdffb18bc94d40f4e94e268d7"⟩
  schedule := iersSchedule
  firstDay := iersFirstDay
  endDay := iersEndDay
  nonempty := by decide
  transitions_interior := by
    intro d hd
    simp [iersSchedule] at hd
    unfold iersFirstDay iersEndDay
    omega

/-- First midnight after the most recent insertion listed in C 71 (2017-01-01). -/
def c71LastInsertionDay : Int := 17167

/-- The effective date (2027-05-20) in the later CGPM Resolution 5, expressed
    as a Gregorian day index. A TAI boundary needs an independently justified offset. -/
def LaterResolution5.effectiveDay : Int := 20958

/-- The maximum absolute UT1 − UTC in seconds in the later CGPM Resolution 5 (2026). -/
def LaterResolution5.tolerance : ℝ := 3600

/-- A supplied UT1 − UTC difference stays within the maximum on the supplied
    period of physical instants. The difference and period are model inputs. -/
def WithinTolerance (maximum : ℝ) (period : Set ℝ) (difference : ℝ → ℝ) : Prop :=
  ∀ t ∈ period, |difference t| ≤ maximum

/-- A hypothetical calendar policy excluding adjustments of either sign from
    the given transition day onward, inclusive. -/
def NoAdjustmentsFrom (s : Schedule) (first : Int) : Prop :=
  ∀ d ≥ first, s.adjustment d = 0

/-- A proposed last positive insertion, permitting later negative adjustments. -/
def LastInsertion (s : Schedule) (day : Int) : Prop :=
  s.adjustment day = 1 ∧ ∀ d > day, s.adjustment d ≠ 1

/-- Agreement of both the baseline and all changes through the given day,
    inclusive. -/
def AgreesThrough (s reference : Schedule) (day : Int) : Prop :=
  s.baseline = reference.baseline ∧ ∀ d ≤ day, s.adjustment d = reference.adjustment d

/-- Equality of the represented adjustment schedules. Signs on days outside
    the transition set and source/expiry metadata are immaterial here. -/
def SameAdjustments (s reference : Schedule) : Prop :=
  s.baseline = reference.baseline ∧ ∀ d, s.adjustment d = reference.adjustment d

noncomputable section

/-- An infinitely smooth unit ramp over a chosen physical window. -/
def smoothRamp {edge left right : ℝ} (hlt : left < right)
    (hl : left ≤ edge) (hr : edge ≤ right) : Ramp edge where
  left := left
  right := right
  left_lt_right := hlt
  left_le_edge := hl
  edge_le_right := hr
  value t := Real.smoothTransition ((t - left) / (right - left))
  continuous_value := Real.smoothTransition.continuous.comp
    ((continuous_id.sub continuous_const).div_const _)
  monotone_value _ _ h := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.mpr hlt.le))
  range_value _ := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  before _ ht := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hlt.le))
  after _ ht := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (sub_pos.mpr hlt)).mpr (by simpa using sub_le_sub_right ht left))

/-- Smooth ramps with the same per-transition TAI windows as the linear profile. -/
def smoothRamps (s : Schedule) (before after : Int → ℝ)
    (hb : ∀ d, 0 ≤ before d) (ha : ∀ d, 0 ≤ after d)
    (hw : ∀ d, 0 < before d + after d) : s.Ramps := fun d =>
  let r := s.linearRamps before after hb ha hw d
  smoothRamp r.left_lt_right r.left_le_edge r.edge_le_right

end
end Silmaril.Numeric.LeapAdjustment
