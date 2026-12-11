module

public import Silmaril.Numeric.Approx.Core.Defs
public import Mathlib.Analysis.Normed.Ring.Basic

/-! # Closed balls and their real radius arithmetic -/

@[expose] public section

namespace Silmaril.Numeric.Approx

/-- Stored center and radius. Neither field requires arithmetic on its carrier. -/
structure Ball (C R : Type*) where
  center : C
  radius : R

namespace Ball

variable {X Y C R : Type*}

/-- Choose the center interpretation independently of the radius representation. -/
def interpret [RealView R] (b : Ball C R) (read : C → X) : Ball X ℝ :=
  ⟨read b.center, toReal b.radius⟩

/-- The distance is explicit so the same data can be used with different geometries.
The first argument is the point, the second is the center. -/
def points (b : Ball X ℝ) (d : X → X → ℝ) : Set X :=
  {x | d x b.center ≤ b.radius}

/-- Scalar observations require finite values for *both* fields. -/
instance [GeneralView C] [GeneralView R] : Enclosure (Ball C R) where
  enclose b := {v | ∃ c r : ℝ, toValue b.center = Value.finite c ∧
    toValue b.radius = Value.finite r ∧ v ∈ Value.finite '' (Ball.mk c r).points dist}

/-- Executable scalar membership when all three fields have exact rational views. -/
def contains [GeneralView C] [GeneralExactView C ℚ] [GeneralView R] [GeneralExactView R ℚ]
    [GeneralView X] [GeneralExactView X ℚ] (b : Ball C R) (x : X) : Bool :=
  match toGeneralExact (κ := ℚ) b.center, toGeneralExact (κ := ℚ) b.radius,
      toGeneralExact (κ := ℚ) x with
  | .num (.some (.some c)), .num (.some (.some r)), .num (.some (.some z)) => decide (|z - c| ≤ r)
  | _, _, _ => false

/-- Read a finite, nonnegative radius without rounding, for any center space. -/
def ratRadius? [GeneralView R] [GeneralExactView R ℚ] (r : R) : Option ℚ :=
  match toGeneralExact (κ := ℚ) r with
  | .num (.some (.some q)) => if 0 ≤ q then some q else none
  | _ => none

/-- Read back a scalar ball for the next exact arithmetic step. -/
def toRat? [GeneralView C] [GeneralExactView C ℚ] [GeneralView R] [GeneralExactView R ℚ]
    (b : Ball C R) : Option (Ball ℚ ℚ) :=
  match toGeneralExact (κ := ℚ) b.center, ratRadius? b.radius with
  | .num (.some (.some c)), some r => some ⟨c, r⟩
  | _, _ => none

/-- Image bound for a map with Lipschitz constant at most `L`. -/
def map (b : Ball X ℝ) (f : X → Y) (L : ℝ) : Ball Y ℝ :=
  ⟨f b.center, L * b.radius⟩

/-- Pay the entire displacement when moving a center. -/
def recenter (b : Ball X ℝ) (d : X → X → ℝ) (c : X) : Ball X ℝ :=
  ⟨c, b.radius + d b.center c⟩

def add [Add X] (a b : Ball X ℝ) : Ball X ℝ :=
  ⟨a.center + b.center, a.radius + b.radius⟩

/-- `u, v` bound the center norms and `r, s` bound the input errors.
The last term accounts for simultaneous perturbations. -/
def mulRadius (u v r s : ℝ) : ℝ := u * s + r * v + r * s

def mul [Mul X] [Norm X] (a b : Ball X ℝ) : Ball X ℝ :=
  ⟨a.center * b.center, mulRadius ‖a.center‖ ‖b.center‖ a.radius b.radius⟩

/-- Exact scalar arithmetic for rational centers and radii. -/
def addRat (a b : Ball ℚ ℚ) : Ball ℚ ℚ :=
  ⟨a.center + b.center, a.radius + b.radius⟩

def mulRat (a b : Ball ℚ ℚ) : Ball ℚ ℚ :=
  ⟨a.center * b.center, |a.center| * b.radius + a.radius * |b.center| + a.radius * b.radius⟩

end Ball

/-- The mathematical center together with a stored approximation and error budget. -/
structure PreBall (X C R : Type*) extends Ball X R where
  approxCenter : C

/-- The ball around the approximation, usable without knowing the mathematical center. -/
def PreBall.stored {X C R : Type*} (a : PreBall X C R) : Ball C R :=
  ⟨a.approxCenter, a.radius⟩

/-- Well-formed pre-ball. For asymmetric distances the exact center is the point
and the approximate center is the reference. -/
structure CertifiedBall {X C : Type*} (d : X → X → ℝ) (read : C → X)
    (R : Type*) [RealView R] extends PreBall X C R where
  nonneg : 0 ≤ toReal radius
  within : d center (read approxCenter) ≤ toReal radius

/-- Mathematical ball around the stored approximation. -/
def CertifiedBall.bound {X C R : Type*} {d : X → X → ℝ} {read : C → X} [RealView R]
    (a : CertifiedBall d read R) : Ball X ℝ :=
  a.toPreBall.stored.interpret read

end Silmaril.Numeric.Approx
