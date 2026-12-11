module

public import Silmaril.Numeric.Approx.Core.Defs
public import Silmaril.Numeric.Ieee754.Defs
public import Silmaril.Numeric.Ieee754.Decimal.Defs
public import Silmaril.Numeric.Ieee754.X87Extended80.Defs
public import Silmaril.Numeric.FixedPoint.Defs

/-! # Format metadata and finite grids -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Formats

/-- A bounded radix format with gradual underflow. Exponents here describe
the leading digit of normal values. -/
structure Floating where
  radix : ℕ
  precision : ℕ
  emin : ℤ
  emax : ℤ
  radix_ge : 2 ≤ radix
  precision_pos : 0 < precision
  ordered : emin ≤ emax
  deriving DecidableEq, Repr

namespace Floating

def binary (f : Ieee754.Std.BinFormat) : Floating where
  radix := 2
  precision := f.prec
  emin := f.emin
  emax := f.emax
  radix_ge := by decide
  precision_pos := f.one_le_prec
  ordered := by unfold Ieee754.Std.BinFormat.emin; have := f.one_le_emax; omega

def decimal (F : Ieee754.DecimalFormat) : Floating where
  radix := 10
  precision := F.prec
  emin := F.emin
  emax := F.emax
  radix_ge := by decide
  precision_pos := by cases F <;> decide
  ordered := by cases F <;> decide

variable (f : Floating)

/-- Inclusive quantum exponent limits for the integer significand. -/
def qmin : ℤ := f.emin - ((f.precision : ℤ) - 1)
def qmax : ℤ := f.emax - ((f.precision : ℤ) - 1)

/-- Exclusive upper bound on the unsigned significand. -/
def limit : ℕ := f.radix ^ f.precision

def quantum (e : ℤ) : ℚ := (f.radix : ℚ) ^ e
def minNormal : ℚ := f.quantum f.emin
def maxFinite : ℚ := (f.limit - 1 : ℕ) * f.quantum f.qmax

/-- Available digits at leading exponent `e`. Outside the nonzero range the
capacity is zero. This counts positions, including trailing zeros. -/
def digitsAt (e : ℤ) : ℕ :=
  if e > f.emax then 0 else min f.precision (e - f.qmin + 1).toNat

/-- The finite signed grid. Multiple coefficient/exponent pairs may agree. -/
def Contains (q : ℚ) : Prop :=
  ∃ n : ℕ, ∃ e : ℤ, n < f.limit ∧ f.qmin ≤ e ∧ e ≤ f.qmax ∧
    |q| = n * f.quantum e

end Floating

/-- A uniform grid with inclusive signed coefficient limits. -/
structure Quantized where
  lower : ℤ
  upper : ℤ
  step : ℚ
  step_pos : 0 < step
  deriving DecidableEq, Repr

def Quantized.fixed (F : FixedPoint.Format) : Quantized :=
  ⟨F.storage.minValue, F.storage.maxValue, F.step, Ieee754.FlagSpec.two_zpow_pos _⟩

def Quantized.Contains (f : Quantized) (q : ℚ) : Prop :=
  ∃ k : ℤ, f.lower ≤ k ∧ k ≤ f.upper ∧ q = k * f.step

inductive Format where
  | floating (f : Floating)
  | quantized (f : Quantized)
  deriving DecidableEq, Repr

def Format.Contains : Format → ℚ → Prop
  | .floating f => f.Contains
  | .quantized f => f.Contains

class HasFormat (α : Type*) where
  format : Format

export HasFormat (format)

/-- Keep the original register image, even for pseudo-denormals. Only images
supported under the hardware reading have a numerical interpretation. -/
structure Supported80 where
  raw : Ieee754.X87Extended80
  valid : raw.canonical? ≠ none
  deriving DecidableEq, Repr

def Supported80.ofRaw? (x : Ieee754.X87Extended80) : Option Supported80 :=
  if h : x.canonical? ≠ none then some ⟨x, h⟩ else none

instance (F : Ieee754.Std.Interchange) : HasFormat (Ieee754.Binary F) :=
  ⟨.floating (.binary F.fmt)⟩
instance : HasFormat Ieee754.F32 := ⟨format Ieee754.Binary32⟩
instance : HasFormat Ieee754.F64 := ⟨format Ieee754.Binary64⟩
instance (F : Ieee754.DecimalFormat) : HasFormat (Ieee754.Decimal F) :=
  ⟨.floating (.decimal F)⟩
instance : HasFormat Supported80 := ⟨.floating (.binary .x87Extended)⟩
instance (F : FixedPoint.Format) : HasFormat (FixedPoint.Number F) := ⟨.quantized (.fixed F)⟩

/-- An executable observation. Signaling status, NaN payloads and zero signs
belong to the input, not the ordered value. -/
def datumExact : Ieee754.Std.Datum → General ℚ
  | .nan _ => .nan
  | .inf s => if s then ⊥ else ⊤
  | .fin s m => .num (Extended.finite (Ieee754.Std.signed s m))

instance : GeneralView Ieee754.Std.Datum := ⟨fun d => toValue (datumExact d)⟩
instance : GeneralExactView Ieee754.Std.Datum ℚ := ⟨datumExact, fun _ => rfl⟩

instance (F : Ieee754.Std.Interchange) : GeneralView (Ieee754.Binary F) :=
  ⟨fun x => toValue x.datum⟩
instance (F : Ieee754.Std.Interchange) : GeneralExactView (Ieee754.Binary F) ℚ :=
  ⟨fun x => datumExact x.datum, fun _ => rfl⟩

instance : GeneralView Ieee754.F32 := ⟨fun x => toValue (Ieee754.Binary32.equivF32.symm x)⟩
instance : GeneralView Ieee754.F64 := ⟨fun x => toValue (Ieee754.Binary64.equivF64.symm x)⟩
instance : GeneralExactView Ieee754.F32 ℚ :=
  ⟨fun x => datumExact (Ieee754.Binary32.equivF32.symm x).datum, fun _ => rfl⟩
instance : GeneralExactView Ieee754.F64 ℚ :=
  ⟨fun x => datumExact (Ieee754.Binary64.equivF64.symm x).datum, fun _ => rfl⟩

instance : GeneralView Supported80 := ⟨fun x => toValue x.raw.datum⟩
instance : GeneralExactView Supported80 ℚ := ⟨fun x => datumExact x.raw.datum, fun _ => rfl⟩

instance (F : Ieee754.DecimalFormat) : GeneralView (Ieee754.Decimal F) :=
  ⟨fun x => toValue x.datum⟩
instance (F : Ieee754.DecimalFormat) : GeneralExactView (Ieee754.Decimal F) ℚ :=
  ⟨fun x => datumExact x.datum, fun _ => rfl⟩

instance (F : FixedPoint.Format) : RealView (FixedPoint.Number F) := ⟨FixedPoint.Number.toReal⟩
instance (F : FixedPoint.Format) : ExactView (FixedPoint.Number F) ℚ :=
  ⟨FixedPoint.Number.toRat, fun _ => rfl⟩

/-- Finite observations are exactly the advertised rational grid. -/
class LawfulFormat (α : Type*) [GeneralView α] [HasFormat α] : Prop where
  contains : ∀ (x : α) (r : ℝ), toValue x = Value.finite r →
    ∃ q : ℚ, r = (q : ℝ) ∧ (format α).Contains q
  realizes : ∀ q : ℚ, (format α).Contains q → Representable α (Value.finite q)

/-- The operation fixes the rounding direction and overflow/subnormal behavior.
On permitted inputs it succeeds, returns a finite value and meets the budget. -/
def ErrorContract {ι α : Type*} [GeneralView α] (run : ι → Option α)
    (permitted : ι → Prop) (target budget : ι → ℚ) : Prop :=
  ∀ i, permitted i → ∃ y q, run i = some y ∧ toValue y = Value.finite (q : ℚ) ∧
    |q - target i| ≤ budget i

end Silmaril.Numeric.Approx.Formats
