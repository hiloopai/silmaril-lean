module

public import Mathlib.Data.Rat.Defs

/-! # FK4 and Basic FK5 astrometric catalogue schemas

These are decoded science fields from CDS I/143 `fk4_1950.dat` and I/149A
`catalog`. See `docs/projects/numerics/fundamental-star-catalogues.md` for source
pins, column locators, the FK4 Supplement and FK5 Extension descriptors, and
the scope of the catalogue comparison.
-/

@[expose] public section

namespace Silmaril.Science.Astronomy.Catalogue.Fundamental

inductive ReferenceSystem where
  | fk4
  | fk5
  deriving DecidableEq

/-- Equator and equinox used for the coordinate axes. -/
inductive Equinox where
  | b1950
  | j2000
  deriving DecidableEq

/-- Standard epoch to which the tabulated place and motion refer. -/
inductive CatalogueEpoch where
  | b1950
  | j2000
  deriving DecidableEq

/-- Mean epoch of the contributing observations for one coordinate, as printed
in the machine catalogue. This year label supplies no physical time scale. -/
structure ObservingEpoch where
  yearsSince1900 : ℚ
  deriving DecidableEq

inductive Century where
  | tropical
  | julian
  deriving DecidableEq

def ReferenceSystem.properMotionCentury : ReferenceSystem → Century
  | .fk4 => .tropical
  | .fk5 => .julian

/-- Canonical right ascension digits, with a millisecond of RA time as the last unit. -/
structure RightAscension where
  hours : Fin 24
  minutes : Fin 60
  milliseconds : Fin 60000

/-- Right ascension in milliarcseconds of coordinate angle. A millisecond of
RA time spans 15 milliarcseconds of angle. -/
def RightAscension.milliarcseconds (ra : RightAscension) : Nat :=
  15 * (3600000 * ra.hours.val + 60000 * ra.minutes.val + ra.milliseconds.val)

/-- Right ascension in arcseconds of coordinate angle, with display origin at zero. -/
def RightAscension.arcseconds (ra : RightAscension) : ℚ :=
  (ra.milliarcseconds : ℚ) / 1000

/-- Signed declination digits. At either pole the subordinate digits must be zero. -/
structure Declination where
  negative : Bool
  degrees : Fin 91
  arcminutes : Fin 60
  centiarcseconds : Fin 6000
  atPole : degrees.val = 90 → arcminutes.val = 0 ∧ centiarcseconds.val = 0

/-- Signed arcseconds of declination. A displayed negative zero has angle zero. -/
def Declination.arcseconds (dec : Declination) : ℚ :=
  let magnitude : ℚ :=
    (360000 * dec.degrees.val + 6000 * dec.arcminutes.val + dec.centiarcseconds.val : Nat)
  (if dec.negative then -magnitude else magnitude) / 100

/-- Right ascension coordinate motion in seconds of RA time per indicated century. -/
structure RaTimeRate (century : Century) where
  secondsOfTime : ℚ

/-- Coordinate derivative dα/dt in arcseconds per indicated century.
The on-sky projection cos(δ) · dα/dt is a separate quantity. -/
structure RaAngularRate (century : Century) where
  arcseconds : ℚ

def RaTimeRate.toAngular {century : Century} (rate : RaTimeRate century) :
    RaAngularRate century :=
  ⟨15 * rate.secondsOfTime⟩

/-- The common astrometric fields in the units of the position and rate columns. -/
structure Astrometry (system : ReferenceSystem) (equinox : Equinox) (epoch : CatalogueEpoch) where
  ra : RightAscension
  dec : Declination
  raProperMotion : RaTimeRate system.properMotionCentury
  decArcsecondsPerCentury : ℚ

/-- The common astrometric fields with both coordinates and rates in angular
units, retaining the source system, equinox, catalogue epoch and century. -/
structure AngularAstrometry
    (system : ReferenceSystem) (equinox : Equinox) (epoch : CatalogueEpoch) where
  raArcseconds : ℚ
  decArcseconds : ℚ
  raProperMotion : RaAngularRate system.properMotionCentury
  decArcsecondsPerCentury : ℚ

/-- Exact change of display units in the same reference system and at the same epoch. -/
def Astrometry.toAngular {system : ReferenceSystem} {equinox : Equinox}
    {epoch : CatalogueEpoch} (place : Astrometry system equinox epoch) :
    AngularAstrometry system equinox epoch where
  raArcseconds := place.ra.arcseconds
  decArcseconds := place.dec.arcseconds
  raProperMotion := place.raProperMotion.toAngular
  decArcsecondsPerCentury := place.decArcsecondsPerCentury

/-- The position errors at the respective mean observing epochs and the
proper-motion errors. FK5 position/rate errors have been rescaled from
milliseconds of RA time and centiarcseconds into seconds of RA time and arcseconds. -/
structure MeanObservations (century : Century) where
  raEpoch : ObservingEpoch
  raErrorSecondsOfTime : ℚ
  raMotionError : RaTimeRate century
  decEpoch : ObservingEpoch
  decErrorArcseconds : ℚ
  decMotionErrorArcsecondsPerCentury : ℚ

/-- The six FK4 variation columns. The position variations and the change in
proper motion are stored independently of the tabulated proper motion. -/
structure Fk4Variation where
  raPositionSecondsOfTimePerTropicalCentury : ℚ
  raHalfSecularSecondsOfTimePerTropicalCenturySquared : ℚ
  raMotionChangeSecondsOfTimePerTropicalCenturySquared : ℚ
  decPositionArcsecondsPerTropicalCentury : ℚ
  decHalfSecularArcsecondsPerTropicalCenturySquared : ℚ
  decMotionChangeArcsecondsPerTropicalCenturySquared : ℚ

/-- Astrometric selection of an I/143 `fk4_1950.dat` entry. -/
structure Fk4Row where
  number : Nat
  b1950 : Astrometry .fk4 .b1950 .b1950
  variation : Fk4Variation
  observations : MeanObservations .tropical
  parallaxArcseconds : Option ℚ

/-- Astrometric selection of an I/149A Basic FK5 entry. Both positions and
motions use the FK5 reference system. -/
structure BasicFk5Row where
  number : Nat
  j2000 : Astrometry .fk5 .j2000 .j2000
  b1950 : Astrometry .fk5 .b1950 .b1950
  observations : MeanObservations .julian
  parallaxArcseconds : Option ℚ
  radialVelocityKmPerSecond : Option ℚ

end Silmaril.Science.Astronomy.Catalogue.Fundamental
