module

public import Silmaril.Numeric.Approx.Core.Defs
public import Init.Data.Erased

/-! # Approximation and actual value, in that order -/

@[expose] public section

namespace Silmaril.Numeric.Approx

universe u v

/-- The two carriers are independent. The pair alone asserts no accuracy claim. -/
structure Witness (A : Type u) (S : Type v) where
  approx : A
  actual : S

/-- Compiled code keeps the approximation. Proofs can recover the entire pair. -/
structure ErasedWitness (A : Type u) (S : Type v) where
  approx : A
  actual : Erased S

/-- Logical observation of the actual component, independent of the approximation's view. -/
class SymbolicView (W : Type*) where
  symbolicValue : W → Value

export SymbolicView (symbolicValue)

variable {A B C S T U κ : Type*}

namespace Witness

instance [RealView A] : RealView (Witness A S) := ⟨fun w => toReal w.approx⟩
instance [ExtendedView A] : ExtendedView (Witness A S) := ⟨fun w => toExtended w.approx⟩
instance [GeneralView A] : GeneralView (Witness A S) := ⟨fun w => toValue w.approx⟩

instance [RealView A] [RealView κ] [ExactView A κ] : ExactView (Witness A S) κ :=
  ⟨fun w => toExact w.approx, fun w => ExactView.coherent (κ := κ) w.approx⟩

instance [ExtendedView A] [RealView κ] [ExtendedExactView A κ] :
    ExtendedExactView (Witness A S) κ :=
  ⟨fun w => toExtendedExact w.approx, fun w => ExtendedExactView.coherent (κ := κ) w.approx⟩

instance [GeneralView A] [RealView κ] [GeneralExactView A κ] :
    GeneralExactView (Witness A S) κ :=
  ⟨fun w => toGeneralExact w.approx, fun w => GeneralExactView.coherent (κ := κ) w.approx⟩

instance [GeneralView S] : SymbolicView (Witness A S) :=
  ⟨fun w => toValue w.actual⟩

def erase (w : Witness A S) : ErasedWitness A S := ⟨w.approx, .mk w.actual⟩

/-- Explicit casts of each carrier. No preservation of the interpretations is assumed. -/
def map (f : A → B) (g : S → T) (w : Witness A S) : Witness B T :=
  ⟨f w.approx, g w.actual⟩

def lift₂ (f : A → B → C) (g : S → T → U) (x : Witness A S) (y : Witness B T) :
    Witness C U :=
  ⟨f x.approx y.approx, g x.actual y.actual⟩

instance [Add A] [Add S] : Add (Witness A S) := ⟨lift₂ (· + ·) (· + ·)⟩
instance [Mul A] [Mul S] : Mul (Witness A S) := ⟨lift₂ (· * ·) (· * ·)⟩

end Witness

namespace ErasedWitness

instance [RealView A] : RealView (ErasedWitness A S) := ⟨fun w => toReal w.approx⟩
instance [ExtendedView A] : ExtendedView (ErasedWitness A S) := ⟨fun w => toExtended w.approx⟩
instance [GeneralView A] : GeneralView (ErasedWitness A S) := ⟨fun w => toValue w.approx⟩

instance [RealView A] [RealView κ] [ExactView A κ] : ExactView (ErasedWitness A S) κ :=
  ⟨fun w => toExact w.approx, fun w => ExactView.coherent (κ := κ) w.approx⟩

instance [ExtendedView A] [RealView κ] [ExtendedExactView A κ] :
    ExtendedExactView (ErasedWitness A S) κ :=
  ⟨fun w => toExtendedExact w.approx, fun w => ExtendedExactView.coherent (κ := κ) w.approx⟩

instance [GeneralView A] [RealView κ] [GeneralExactView A κ] :
    GeneralExactView (ErasedWitness A S) κ :=
  ⟨fun w => toGeneralExact w.approx, fun w => GeneralExactView.coherent (κ := κ) w.approx⟩

noncomputable instance [GeneralView S] : SymbolicView (ErasedWitness A S) :=
  ⟨fun w => toValue w.actual.out⟩

noncomputable def reveal (w : ErasedWitness A S) : Witness A S :=
  ⟨w.approx, w.actual.out⟩

/-- The symbolic cast itself is erased, so it can be noncomputable. -/
def map (f : A → B) (g : Erased (S → T)) (w : ErasedWitness A S) : ErasedWitness B T :=
  ⟨f w.approx, .mk (g.out w.actual.out)⟩

def lift₂ (f : A → B → C) (g : Erased (S → T → U))
    (x : ErasedWitness A S) (y : ErasedWitness B T) : ErasedWitness C U :=
  ⟨f x.approx y.approx, .mk (g.out x.actual.out y.actual.out)⟩

instance [Add A] [Add S] : Add (ErasedWitness A S) := ⟨lift₂ (· + ·) (.mk (· + ·))⟩
instance [Mul A] [Mul S] : Mul (ErasedWitness A S) := ⟨lift₂ (· * ·) (.mk (· * ·))⟩

end ErasedWitness

namespace Witness

/-- Four outcomes. In particular, NaN compared with itself is unordered. -/
def compareNum {D : Type*} [LinearOrder D] : WithNaN D → WithNaN D → Option Ordering
  | .num a, .num b => some (if a < b then .lt else if b < a then .gt else .eq)
  | _, _ => none

/-- Executable on carriers with a coherent rational observation. No symbolic view is required. -/
def compare? [GeneralView A] [GeneralView B] [GeneralExactView A ℚ] [GeneralExactView B ℚ]
    (x : A) (y : B) : Option Ordering :=
  compareNum (toGeneralExact (κ := ℚ) x) (toGeneralExact (κ := ℚ) y)

/-- Agreement of the entire four-way comparison, including the unordered case. -/
def ComparisonCorrect [GeneralView A] [GeneralView B] [SymbolicView A] [SymbolicView B]
    (x : A) (y : B) : Prop :=
  compareNum (toValue x) (toValue y) = compareNum (symbolicValue x) (symbolicValue y)

/-- Conservative absolute error. Equal infinities agree, but even two NaNs incur infinite error. -/
noncomputable def valueError : Value → Value → ENNReal
  | .num (some (some a)), .num (some (some x)) => ENNReal.ofReal |a - x|
  | .num none, .num none => 0
  | .num (some none), .num (some none) => 0
  | _, _ => ⊤

noncomputable def error [GeneralView A] [SymbolicView A] (w : A) : ENNReal :=
  valueError (toValue w) (symbolicValue w)

/-- A finite pair with an absolute error budget. Both observations are required. -/
structure Finite [GeneralView A] [SymbolicView A] (w : A) (a x e : ℝ) : Prop where
  approx_eq : toValue w = Value.finite a
  actual_eq : symbolicValue w = Value.finite x
  bound : |a - x| ≤ e

end Witness
end Silmaril.Numeric.Approx
