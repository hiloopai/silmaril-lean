module

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

/-! # Civil and solar noon on a common time coordinate -/

@[expose] public section

namespace Silmaril.Science.Astronomy.Noon

noncomputable section

/-- Seconds per turn of the conventional solar clock. This is a phase period. -/
def daySeconds : ℝ := 86400

theorem daySeconds_pos : 0 < daySeconds := by norm_num [daySeconds]

/-- An east-positive longitude lift in degrees, expressed in solar-clock seconds. -/
def longitudeSeconds (longitudeDegrees : ℝ) : ℝ := 240 * longitudeDegrees

/-- The nominal 12:00 wall coordinate of a civil date and the selected solar day.
    A shift of `k` selects the solar phase `civilTarget + k * daySeconds`. -/
structure DayAssociation where
  civilTarget : ℝ
  solarDayShift : ℤ
  longitudeDegrees : ℝ

def DayAssociation.solarTarget (day : DayAssociation) : ℝ :=
  day.civilTarget + (day.solarDayShift : ℝ) * daySeconds

/-- Longitude minus civil offset, adjusted for the selected solar day. -/
def DayAssociation.mismatch (day : DayAssociation) (offset : ℝ) : ℝ :=
  longitudeSeconds day.longitudeDegrees - offset - (day.solarDayShift : ℝ) * daySeconds

/-- Change representatives of the same longitude and shift the solar phase
    target by the matching number of turns. -/
def DayAssociation.reindex (day : DayAssociation) (turns : ℤ) : DayAssociation :=
  { day with
    solarDayShift := day.solarDayShift + turns
    longitudeDegrees := day.longitudeDegrees + 360 * (turns : ℝ) }

/-- A resolved civil noon. The offset is wall minus reference time in seconds. -/
structure CivilCandidate (civilTarget : ℝ) where
  instant : ℝ
  offset : ℝ
  wall_eq : instant + offset = civilTarget

/-- The supplied inverse-image candidates. `Complete` means the input covers all
    possible preimages for this target. A horizon-limited lookup may lack that evidence. -/
structure CivilCandidates (civilTarget : ℝ) where
  candidates : Set (CivilCandidate civilTarget)
  Complete : Prop

def CivilCandidates.IsGap {target : ℝ} (result : CivilCandidates target) : Prop :=
  result.Complete ∧ result.candidates = ∅

def CivilCandidates.IsUnique {target : ℝ} (result : CivilCandidates target) : Prop :=
  result.Complete ∧ ∃ c, result.candidates = {c}

/-- Two distinct supported instants already witness a fold under partial coverage. -/
def CivilCandidates.IsFold {target : ℝ} (result : CivilCandidates target) : Prop :=
  ∃ c ∈ result.candidates, ∃ d ∈ result.candidates, c.instant ≠ d.instant

/-- Corrections are functions of the common reference coordinate. `ut1Correction`
    is UT1 minus that coordinate, hence UT1 minus UTC on an ordinary UTC chart.
    `eot` is apparent solar time minus mean solar time, in seconds. -/
structure SolarModel where
  ut1Correction : ℝ → ℝ
  eot : ℝ → ℝ

def SolarModel.mean (ut1Correction : ℝ → ℝ) : SolarModel := ⟨ut1Correction, fun _ => 0⟩

def SolarModel.phase (model : SolarModel) (day : DayAssociation) (t : ℝ) : ℝ :=
  t + longitudeSeconds day.longitudeDegrees + model.ut1Correction t + model.eot t

/-- Phase excess in seconds at a supplied event. A zero is an exact root of
    this model. An independently observed transit can instead carry a residual. -/
def SolarModel.residual (model : SolarModel) (day : DayAssociation) (t : ℝ) : ℝ :=
  model.phase day t - day.solarTarget

/-- The solution obtained by freezing both corrections at `sample`. -/
def SolarModel.frozenNoon (model : SolarModel) (day : DayAssociation) (sample : ℝ) : ℝ :=
  day.solarTarget - longitudeSeconds day.longitudeDegrees -
    model.ut1Correction sample - model.eot sample

/-- Civil minus solar on the chosen day association, positive when civil noon is later. -/
def signedDifference {target : ℝ} (civil : CivilCandidate target) (solarInstant : ℝ) : ℝ :=
  civil.instant - solarInstant

/-- Signed representative of a difference modulo one turn in `(-43200, 43200]`. -/
def circularDifference (difference : ℝ) : ℝ :=
  toIocMod daySeconds_pos (-daySeconds / 2) difference

/-- One comparison with explicit date, site, zone and model identifiers. Separate
    candidates of the same civil reading can occur as distinct cases. -/
structure Case (Date Site Zone Model : Type*) where
  date : Date
  site : Site
  zone : Zone
  model : Model
  day : DayAssociation
  civil : CivilCandidate day.civilTarget
  solarInstant : ℝ

def Case.signedDifference {Date Site Zone Model : Type*} (c : Case Date Site Zone Model) : ℝ :=
  Noon.signedDifference c.civil c.solarInstant

/-- Restrict the supplied support to the requested zone set. Date, site and model
    correlations already present in the support are preserved. -/
def inZones {Date Site Zone Model : Type*} (support : Set (Case Date Site Zone Model))
    (zones : Set Zone) : Set (Case Date Site Zone Model) :=
  {c ∈ support | c.zone ∈ zones}

/-- The absolute magnitudes over exactly the supplied set of supported cases.
    The score can use either the signed or the circular difference. -/
def magnitudes {ι : Type*} (support : Set ι) (difference : ι → ℝ) : Set ℝ :=
  (fun c => |difference c|) '' support

end

end Silmaril.Science.Astronomy.Noon
