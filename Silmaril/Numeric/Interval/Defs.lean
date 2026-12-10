module

public import Silmaril.Numeric.Approx.Formats.Defs
public import Silmaril.Numeric.Approx.Ball.Defs

/-! # Closed intervals with packed IEEE endpoints -/

@[expose] public section

namespace Silmaril.Numeric

open Ieee754

/-- Raw endpoints retain their bits. Use `ofBounds` for checked construction. -/
inductive Interval (F : Std.Interchange) where
  | invalid
  | empty
  | cc (lo hi : Binary F)
  deriving DecidableEq, Repr

abbrev Interval32 := Interval .binary32
abbrev Interval64 := Interval .binary64

namespace Interval

variable {F : Std.Interchange}

/-- Unordered input is invalid. A reversed pair is empty. Both zero orders are valid. -/
def ofBounds (lo hi : Binary F) : Interval F :=
  match lo.datum.compareValue hi.datum with
  | none => .invalid
  | some .gt => .empty
  | some _ => .cc lo hi

def normalize : Interval F → Interval F
  | .cc l u => ofBounds l u
  | i => i

def infinity (F : Std.Interchange) (negative : Bool) : Binary F :=
  (Binary.deliver F .towardPositive (.inf negative false)).value

def entire (F : Std.Interchange) : Interval F :=
  .cc (infinity F true) (infinity F false)

/-- Includes infinite endpoints. An unordered or reversed pair has no members. -/
def ContainsExt (i : Interval F) (x : EReal) : Prop :=
  match i with
  | .cc l u => Approx.OrderedLE l.datum x ∧ Approx.OrderedLE x u.datum
  | _ => False

/-- Exact real elements need not be representable in F. -/
def Contains (i : Interval F) (x : ℝ) : Prop := i.ContainsExt x

/-- Round exact rational bounds once, directly to the requested format. -/
def ofRat (F : Std.Interchange) (l u : ℚ) : Interval F :=
  if l ≤ u then
    .cc (Binary.ofRatWith .towardNegative l).value (Binary.ofRatWith .towardPositive u).value
  else .empty

/-- Change format outwards. Check order before rounding can collapse distinct inputs. -/
def convert (G : Std.Interchange) (i : Interval F) : Interval G :=
  match i.normalize with
  | .invalid => .invalid
  | .empty => .empty
  | .cc l u =>
    .cc (Binary.convertWith .towardNegative l).value (Binary.convertWith .towardPositive u).value

abbrev to32 (i : Interval F) : Interval32 := convert .binary32 i
abbrev to64 (i : Interval F) : Interval64 := convert .binary64 i

/-- Signed exact endpoints when both are finite. Order is checked by the caller. -/
def finiteBounds? (l u : Binary F) : Option (ℚ × ℚ) :=
  match l.datum, u.datum with
  | .fin s m, .fin t n => some (Std.signed s m, Std.signed t n)
  | _, _ => none

/-- Reject nonfinite fields and negative radii before directed delivery. -/
def ofBall (F : Std.Interchange) {C R : Type*}
    [Approx.GeneralView C] [Approx.GeneralExactView C ℚ]
    [Approx.GeneralView R] [Approx.GeneralExactView R ℚ] (b : Approx.Ball C R) : Interval F :=
  match b.toRat? with
  | none => .invalid
  | some q => ofRat F (q.center - q.radius) (q.center + q.radius)

/-- Exact midpoint and radius. No claim that either fits in the endpoint format. -/
def toBall? (i : Interval F) : Option (Approx.Ball ℚ ℚ) := do
  let .cc l u := i.normalize | none
  let (a, b) ← finiteBounds? l u
  return ⟨(a + b) / 2, (b - a) / 2⟩

end Interval
end Silmaril.Numeric
