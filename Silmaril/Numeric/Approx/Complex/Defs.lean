module

public import Mathlib.Basic.Complex.Basic
public import Silmaril.Numeric.Approx.Core.Defs

/-! Rectangular complex data, with the same scalar type on both axes. -/

@[expose] public section

namespace Silmaril.Numeric.Approx

structure Rect (α : Type*) where
  re : α
  im : α
  deriving DecidableEq, Repr

scoped notation "rect[" a ", " b "]" => Rect.mk a b

namespace Rect

variable {α β κ : Type*}

def map (f : α → β) (z : Rect α) : Rect β := ⟨f z.re, f z.im⟩

def imaginary [OfNat α 0] (b : α) : Rect α := ⟨0, b⟩

instance (n : Nat) [OfNat α 0] [OfNat α n] : OfNat (Rect α) n := ⟨⟨OfNat.ofNat n, 0⟩⟩

instance [OfNat α 0] [OfScientific α] : OfScientific (Rect α) where
  ofScientific m s e := ⟨OfScientific.ofScientific m s e, 0⟩

instance [Neg α] : Neg (Rect α) := ⟨map Neg.neg⟩

def conj [Neg α] (z : Rect α) : Rect α := ⟨z.re, -z.im⟩

def toComplex [RealView α] (z : Rect α) : ℂ := ⟨toReal z.re, toReal z.im⟩

def exact [RealView α] [RealView κ] [ExactView α κ] (z : Rect α) : Rect κ :=
  map toExact z

/-- Independent scalar observations, including mixed exceptional values. -/
def components [GeneralView α] (z : Rect α) : Rect Value := map toValue z

def finitePair? (z : Rect (General κ)) : Option (Rect κ) :=
  match z.re, z.im with
  | .num (.some (.some a)), .num (.some (.some b)) => some ⟨a, b⟩
  | _, _ => none

def exact? [GeneralView α] [RealView κ] [GeneralExactView α κ] (z : Rect α) :
    Option (Rect κ) :=
  finitePair? (map toGeneralExact z)

def toComplex? [GeneralView α] (z : Rect α) : Option ℂ :=
  (finitePair? z.components).map toComplex

/-! Exact finite algorithms. No floating intermediate is rounded. -/

def add (z w : Rect ℚ) : Rect ℚ := ⟨z.re + w.re, z.im + w.im⟩

def sub (z w : Rect ℚ) : Rect ℚ := ⟨z.re - w.re, z.im - w.im⟩

def mul (z w : Rect ℚ) : Rect ℚ :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def scale (k : ℚ) (z : Rect ℚ) : Rect ℚ := ⟨k * z.re, k * z.im⟩

def normSq (z : Rect ℚ) : ℚ := z.re * z.re + z.im * z.im

/-- The unit scale for zero keeps normalization reversible. -/
def factor (z : Rect ℚ) : ℚ :=
  if z = 0 then 1 else max |z.re| |z.im|

def normalized (z : Rect ℚ) : Rect ℚ := z.scale z.factor⁻¹

def scaledMul (z w : Rect ℚ) : Rect ℚ :=
  scale (z.factor * w.factor) (mul z.normalized w.normalized)

/-- Normalize both operands before forming products. Reject the zero divisor. -/
def scaledDiv? (z w : Rect ℚ) : Option (Rect ℚ) :=
  if w = 0 then none else
    let v := w.normalized
    some (scale (z.factor / w.factor / v.normSq) (mul z.normalized v.conj))

end Rect
end Silmaril.Numeric.Approx
