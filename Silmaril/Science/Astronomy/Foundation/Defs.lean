module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Shared astronomy inputs and geometry

An epoch is supplied on a specified scale. Ephemerides and Earth orientation
are partial providers with independent coverage. Angles are in radians.

The frame and epoch conventions are described in [IERS Conventions (2010),
Chapter 5, 10 August 2012 update, §§5.1 and 5.5.3](https://iers-conventions.obspm.fr/content/chapter5/icc5.pdf)
(SHA-256 `9ec6fac43f7037ff43896539d759333fc7e6007176cd72043b38d71cfd3e69c0`).
For barycentric ephemerides see [Park et al., DE440 and DE441, 2021](https://ssd.jpl.nasa.gov/doc/Park.2021.AJ.DE440.pdf)
(SHA-256 `96c3945deb12e0f0843c2bf0703d3542d950cf85ff903b1fe11a501634f68ee0`).
-/

@[expose] public section

namespace Silmaril.Science.Astronomy

noncomputable section

/-- TT for terrestrial dynamical arguments, TDB for barycentric ephemerides,
and UT1 for Earth rotation. -/
inductive Scale where
  | tt | tdb | ut1
  deriving DecidableEq, Repr

/-- Days from numerical JD 2451545.0 on the indexed scale. The zero readings
on different scales can denote different physical instants. -/
structure Epoch (scale : Scale) where
  days : ℝ

/-- Re-express real seconds since 1970-01-01 00:00:00 on the specified scale
as days since JD 2451545.0 on that same scale. -/
def Epoch.ofSecondsSince1970 (scale : Scale) (seconds : ℝ) : Epoch scale :=
  ⟨(seconds - 946728000) / 86400⟩

/-- A Cartesian vector with the Euclidean norm. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Build a Cartesian vector in x, y, z order. -/
def vec3 (x y z : ℝ) : Vec3 := !₂[x, y, z]

/-- Ephemeris bodies. Earth denotes the geocenter. -/
inductive Body where
  | earth | sun | moon
  deriving DecidableEq, Repr

/-- Barycentric position (km) and velocity (km/s) in common ICRS-oriented axes. -/
structure State where
  position : Vec3
  velocity : Vec3

/-- Geometric states indexed by TDB. A provider returns `none` outside its coverage. -/
structure Ephemeris where
  state? : Body → Epoch .tdb → Option State

/-- A provider of GCRS-to-ITRS linear isometries. The supplied TT and UT1
coordinates describe the same observation instant. A provider returns
`none` outside its coverage. -/
structure EarthOrientation where
  celestialToTerrestrial? : Epoch .tt → Epoch .ut1 → Option (Vec3 ≃ₗᵢ[ℝ] Vec3)

/-- The geometric displacement from observer to target, in their common axes. -/
def relativePosition (target observer : State) : Vec3 :=
  target.position - observer.position

/-- Geocentric geometric displacement at the supplied TDB epoch. -/
def Ephemeris.geocentricPosition? (ephemeris : Ephemeris) (body : Body)
    (epoch : Epoch .tdb) : Option Vec3 := do
  let target ← ephemeris.state? body epoch
  let earth ← ephemeris.state? .earth epoch
  pure (relativePosition target earth)

/-- The angle of `(x, y)` in `(-π, π]`. The zero projection has no angle. -/
def atan2? (y x : ℝ) : Option ℝ := by
  classical
  exact if x = 0 ∧ y = 0 then none else some (Complex.arg ⟨x, y⟩)

/-- The representative of an angle in `(-π, π]`. -/
def wrapSigned (angle : ℝ) : ℝ :=
  toIocMod Real.two_pi_pos (-Real.pi) angle

/-- Absolute angular difference modulo a full turn. -/
def angleDistance (a b : ℝ) : ℝ :=
  |wrapSigned (a - b)|

end

end Silmaril.Science.Astronomy
