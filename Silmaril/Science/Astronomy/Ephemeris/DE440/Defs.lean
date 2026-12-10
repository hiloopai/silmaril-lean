module

public import Mathlib.Data.Rat.Floor
public import Silmaril.Science.Astronomy.Foundation.Defs

/-! # DE440 ASCII position records

A caller supplies the logical words of one GROUP 1070 record as exact
rationals, including its two Julian-date bounds. The header pins the
positional subset of GROUP 1050. For sources, hashes and a reproducible
external Mercury witness, see `docs/projects/numerics/de440-ascii.md`.

All dates are on TDB. Channels 1–11 store kilometres in common
ICRF3-aligned axes, with origin encoded by the series. Evaluation is
partial in the supplied record's coverage and shape. The Cartesian bridge
assembles the three direct barycentric components when available. A full
Foundation state also requires a velocity and an appropriate body mapping.
-/

@[expose] public section

namespace Silmaril.Science.Astronomy.Ephemeris.DE440

/-- A Julian date on the TDB argument of the published DE440 coefficients. -/
structure TDBJulianDate where
  jd : ℚ

/-- Rebase the exact TDB argument to Foundation's J2000 day origin. -/
noncomputable def TDBJulianDate.toEpoch (date : TDBJulianDate) : Epoch .tdb :=
  ⟨((date.jd - 2451545 : ℚ) : ℝ)⟩

/-- Selected GROUP 1030/1041 values and the logical record width.
The AU value is the decimal printed in the ASCII header. -/
structure ReleaseHeader where
  startJD : ℚ
  endJD : ℚ
  recordDays : ℚ
  logicalWords : Nat
  asciiAuKm : ℚ

def header : ReleaseHeader :=
  ⟨22871845 / 10, 26889765 / 10, 32, 1018, 149597870699999988 / 1000000000⟩

/-- The 11 Cartesian channels in the DE440 ASCII export. Planet entries
are the centres of their planetary systems. -/
inductive PositionSeries where
  | mercury | venus | earthMoonBarycentre | mars | jupiter | saturn
  | uranus | neptune | pluto | moonGeocentric | sun
  deriving DecidableEq

inductive Centre where
  | solarSystemBarycentre
  | earthGeocentre
  deriving DecidableEq

def PositionSeries.centre : PositionSeries → Centre
  | .moonGeocentric => .earthGeocentre
  | _ => .solarSystemBarycentre

/-- A GROUP 1050 positional triplet, with the one-based word index as printed. -/
structure SeriesLayout where
  firstWord : Nat
  coefficientsPerComponent : Nat
  subintervals : Nat

def PositionSeries.layout : PositionSeries → SeriesLayout
  | .mercury => ⟨3, 14, 4⟩
  | .venus => ⟨171, 10, 2⟩
  | .earthMoonBarycentre => ⟨231, 13, 2⟩
  | .mars => ⟨309, 11, 1⟩
  | .jupiter => ⟨342, 8, 1⟩
  | .saturn => ⟨366, 7, 1⟩
  | .uranus => ⟨387, 6, 1⟩
  | .neptune => ⟨405, 6, 1⟩
  | .pluto => ⟨423, 6, 1⟩
  | .moonGeocentric => ⟨441, 13, 8⟩
  | .sun => ⟨753, 11, 2⟩

/-- One GROUP 1070 record after decoding its logical words. The record
number, printed count and any line padding belong to the enclosing ASCII
file, outside this word array. -/
structure Record where
  words : Array ℚ

/-- A zero-based subinterval and its Chebyshev argument. -/
structure Subinterval (series : PositionSeries) where
  index : Fin series.layout.subintervals
  argument : ℚ
  argument_range : -1 ≤ argument ∧ argument ≤ 1

/-- Require a release-aligned record and choose its subinterval on the
half-open partition. An internal boundary selects the interval to its
right. The release end alone selects the last interval at argument +1. -/
def Record.select? (record : Record) (series : PositionSeries) (date : TDBJulianDate) :
    Option (Subinterval series) := do
  guard (record.words.size = header.logicalWords)
  let start ← record.words[0]?
  let stop ← record.words[1]?
  guard (header.startJD ≤ start ∧ stop ≤ header.endJD ∧ stop - start = header.recordDays)
  let recordIndex := ((start - header.startJD) / header.recordDays).floor
  guard (header.startJD + (recordIndex : ℚ) * header.recordDays = start)
  guard (start ≤ date.jd ∧ (date.jd < stop ∨ (date.jd = stop ∧ stop = header.endJD)))
  let subintervals := series.layout.subintervals
  let scaled := ((date.jd - start) / header.recordDays) * subintervals
  let index := if date.jd = stop then subintervals - 1 else scaled.floor.toNat
  let argument := 2 * (scaled - index) - 1
  if hIndex : index < subintervals then
    if hArgument : -1 ≤ argument ∧ argument ≤ 1 then
      some ⟨⟨index, hIndex⟩, argument, hArgument⟩
    else none
  else none

namespace Chebyshev

/-- The pair of consecutive first-kind values `(Tₙ(x), Tₙ₊₁(x))`. -/
def basisPair (x : ℚ) : Nat → ℚ × ℚ
  | 0 => (1, x)
  | n + 1 =>
    let (current, next) := basisPair x n
    (next, 2 * x * next - current)

def basis (x : ℚ) (n : Nat) : ℚ := (basisPair x n).1

/-- Evaluate coefficients starting at the named Chebyshev degree. -/
def evaluateFrom (x : ℚ) (degree : Nat) : List ℚ → ℚ
  | [] => 0
  | c :: cs => c * basis x degree + evaluateFrom x (degree + 1) cs

/-- Evaluate coefficients given in increasing order of degree. -/
def evaluate (coefficients : List ℚ) (x : ℚ) : ℚ :=
  evaluateFrom x 0 coefficients

end Chebyshev

/-- Evaluate one x, y or z component (axis 0, 1 or 2) in kilometres.
Within a series the file orders data by subinterval, then component, then
degree. The two epoch words participate in the one-based offset. -/
def Record.component? (record : Record) (series : PositionSeries) (axis : Fin 3)
    (date : TDBJulianDate) : Option ℚ := do
  let selected ← record.select? series date
  let layout := series.layout
  let count := layout.coefficientsPerComponent
  let offset := layout.firstWord - 1 + (selected.index.val * 3 + axis.val) * count
  let coefficients := record.words.extract offset (offset + count)
  guard (coefficients.size = count)
  pure (Chebyshev.evaluate coefficients.toList selected.argument)

/-- Assemble a direct barycentric position in Foundation's axes and
Euclidean vector type. A geocentric lunar record requires its own origin
treatment before it can supply a barycentric position. -/
noncomputable def Record.barycentricPosition? (record : Record) (series : PositionSeries)
    (date : TDBJulianDate) : Option Vec3 := do
  guard (series.centre = .solarSystemBarycentre)
  let x ← record.component? series 0 date
  let y ← record.component? series 1 date
  let z ← record.component? series 2 date
  pure (vec3 (x : ℝ) (y : ℝ) (z : ℝ))

end Silmaril.Science.Astronomy.Ephemeris.DE440
