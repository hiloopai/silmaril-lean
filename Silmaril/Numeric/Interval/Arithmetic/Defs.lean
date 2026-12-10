module

public import Silmaril.Numeric.Interval.Defs
public import Mathlib.Data.EReal.Inv

/-! # Outward arithmetic on closed IEEE intervals -/

@[expose] public section

namespace Silmaril.Numeric.Interval

open Ieee754

variable {F : Std.Interchange}

inductive Op where
  | add | sub | mul | div
  deriving DecidableEq, Repr

/-- Domain of the partial extended operations. Mathlib totalizes these
operations, so callers must exclude the indeterminate forms explicitly. -/
def Op.Defined (op : Op) (x y : EReal) : Prop :=
  match op with
  | .add => ¬ (x = ⊤ ∧ y = ⊥ ∨ x = ⊥ ∧ y = ⊤)
  | .sub => ¬ (x = ⊤ ∧ y = ⊤ ∨ x = ⊥ ∧ y = ⊥)
  | .mul => ¬ (x = 0 ∧ (y = ⊤ ∨ y = ⊥) ∨ (x = ⊤ ∨ x = ⊥) ∧ y = 0)
  | .div => y ≠ 0 ∧ ¬ ((x = ⊤ ∨ x = ⊥) ∧ (y = ⊤ ∨ y = ⊥))

noncomputable def Op.ext (op : Op) (x y : EReal) : EReal :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y

/-- Four exact corners, followed by just two directed roundings. -/
def product (F : Std.Interchange) (a b c d : ℚ) : Interval F :=
  ofRat F (min (min (a * c) (a * d)) (min (b * c) (b * d)))
    (max (max (a * c) (a * d)) (max (b * c) (b * d)))

/-- Invalid dominates empty. Arithmetic on nonempty unbounded inputs
conservatively returns entire. No IEEE invalid operation is needed. -/
def onFinite₂ (f : Binary F → Binary F → Binary F → Binary F → ℚ → ℚ → ℚ → ℚ → Interval F)
    (i j : Interval F) : Interval F :=
  match i.normalize, j.normalize with
  | .invalid, _ | _, .invalid => .invalid
  | .empty, _ | _, .empty => .empty
  | .cc l u, .cc v w =>
    match finiteBounds? l u, finiteBounds? v w with
    | some (a, b), some (c, d) => f l u v w a b c d
    | _, _ => entire F

/-- Exact real images. Addition keeps the IEEE zero signs. The other
rational hulls deliver exact rational zero as positive zero. -/
def binary (op : Op) (i j : Interval F) : Interval F :=
  onFinite₂ (fun l u v w a b c d =>
    match op with
    | .add => .cc (Binary.addWith .towardNegative l v).value (Binary.addWith .towardPositive u w).value
    | .sub => ofRat F (a - d) (b - c)
    | .mul => product F a b c d
    | .div => if c ≤ 0 ∧ 0 ≤ d then entire F else product F a b d⁻¹ c⁻¹) i j

abbrev add := binary (F := F) .add
abbrev sub := binary (F := F) .sub
abbrev mul := binary (F := F) .mul
abbrev div := binary (F := F) .div

/-- Use the diagonal, including the interior minimum when the interval crosses zero. -/
def square (i : Interval F) : Interval F :=
  match i.normalize with
  | .invalid => .invalid
  | .empty => .empty
  | .cc l u =>
    match finiteBounds? l u with
    | none => .cc 0 (infinity F false)
    | some (a, b) =>
      ofRat F (if a ≤ 0 ∧ 0 ≤ b then 0 else min (a * a) (b * b)) (max (a * a) (b * b))

/-- Restrict to the nonnegative part before taking square roots. -/
def sqrt (i : Interval F) : Interval F :=
  match i.normalize with
  | .invalid => .invalid
  | .empty => .empty
  | .cc l u =>
    if u.datum.compareValue (.fin false 0) = some .lt then .empty else
    .cc (if l.datum.compareValue (.fin false 0) = some .lt then 0
         else (Binary.sqrtWith .towardNegative l).value) (Binary.sqrtWith .towardPositive u).value

end Silmaril.Numeric.Interval
