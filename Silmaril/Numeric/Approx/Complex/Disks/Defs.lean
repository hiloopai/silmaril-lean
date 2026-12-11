module

public import Silmaril.Numeric.Approx.Complex.Bounds.Defs
public import Silmaril.Numeric.Approx.Literal.Defs

/-! Executable complex disks with rational radii. -/

@[expose] public section

namespace Silmaril.Numeric.Approx

abbrev RatDisk := Ball (Rect ℚ) ℚ

namespace RatDisk

open Ieee754

def upper (p : Rect ℚ) : ℚ := |p.re| + |p.im|
def lower (p : Rect ℚ) : ℚ := max |p.re| |p.im|

def read (b : RatDisk) : Ball ℂ ℝ := b.interpret Rect.toComplex

/-- Enlarge the disk by an upper bound on the exact center displacement. -/
def store? {C : Type*} [GeneralView C] [GeneralExactView C ℚ]
    (b : RatDisk) (c : Rect C) : Option (Ball (Rect C) ℚ) :=
  match c.exact? (κ := ℚ) with
  | none => none
  | some q => if b.radius < 0 then none else some ⟨c, b.radius + upper (b.center.sub q)⟩

/-- Resume rational arithmetic on a stored center without another conversion error. -/
def recover? {C : Type*} [GeneralView C] [GeneralExactView C ℚ]
    (e : Ball (Rect C) ℚ) : Option RatDisk :=
  (e.center.exact? (κ := ℚ)).map fun q => ⟨q, e.radius⟩

/-- Select the format and rounding direction explicitly. -/
def round? (F : Std.Interchange) (m : RoundingMode) (b : RatDisk) :
    Option (Ball (Rect (Binary F)) ℚ) :=
  store? b ((b.center.roundWith F m).map Result.value)

/-- Evaluate both signed literals using the scalar notation instances. -/
def literal? (C : Type*) [OfScientific C] [Neg C] [GeneralView C] [GeneralExactView C ℚ]
    (l : Rect Literal) : Option (Ball (Rect C) ℚ) :=
  store? ⟨l.map Literal.value, 0⟩ (l.map Literal.notationValue)

def add (a b : RatDisk) : RatDisk :=
  ⟨a.center.add b.center, a.radius + b.radius⟩

def sub (a b : RatDisk) : RatDisk :=
  ⟨a.center.sub b.center, a.radius + b.radius⟩

def mul (a b : RatDisk) : RatDisk :=
  ⟨a.center.scaledMul b.center,
    upper a.center * b.radius + a.radius * upper b.center + a.radius * b.radius⟩

/-- Lower bound on distance from zero when the disk excludes zero.
Rationalize the difference of the norm and radius, then bound its
denominator from above. Keep the coordinate bound if it is stronger. -/
def gap (b : RatDisk) : ℚ :=
  max (lower b.center - b.radius)
    ((b.center.normSq - b.radius ^ 2) / (upper b.center + b.radius))

/-- Reject negative radii and any closed divisor disk containing zero. -/
def div? (a b : RatDisk) : Option RatDisk := do
  if a.radius < 0 ∨ b.radius < 0 ∨ b.center.normSq ≤ b.radius ^ 2 then none else
    let q ← a.center.scaledDiv? b.center
    return ⟨q, (a.radius + upper q * b.radius) / gap b⟩

end RatDisk
end Silmaril.Numeric.Approx
