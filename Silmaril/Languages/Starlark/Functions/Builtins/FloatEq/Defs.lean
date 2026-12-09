module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.FloatEq

open Lists

/-- `math.IsNaN` on IEEE encodings, ignoring the sign and preserving all
payloads (including signaling NaNs). -/
def isNaN (bits : UInt64) : Bool := Binary64.abs bits > 0x7ff0000000000000

/-- The pinned test host's comparison, not Starlark numeric equality and not
an ordered distance across signs. The additions are wrapping UInt64. -/
def compareBits (left right : UInt64) : Bool :=
  if isNaN left then isNaN right
  else if isNaN right then false
  else left == right || (Binary64.abs left == 0 && Binary64.abs right == 0) ||
    left == right + 1 || right == left + 1

def floatBits? : Lists.Value → Option UInt64
  | .scalar (.float bits) => some bits
  | _ => none

/-- The positional path after the ordinary argument-list checks. Only actual
floats are admitted, and the first failed type check wins. -/
def pair (left right : Lists.Value) : Except Error Lists.Value :=
  match floatBits? left with
  | none => .error (.floatEqArgument 1 left)
  | some x => match floatBits? right with
    | none => .error (.floatEqArgument 2 right)
    | some y => .ok (.scalar (.bool (compareBits x y)))

/-- Bit-level specification of the pinned host's result. In particular the
largest finite values neighbor their own sign's infinity, while opposite
signs are not put in monotone floating-point order. -/
def Near (x y : UInt64) : Prop :=
  let NaN := fun bits => 0x7ff0000000000000 < Binary64.abs bits
  (NaN x ∧ NaN y) ∨
    (¬ NaN x ∧ ¬ NaN y ∧
      (x = y ∨ (Binary64.abs x = 0 ∧ Binary64.abs y = 0) ∨ x = y + 1 ∨ y = x + 1))

inductive ChecksPair : Lists.Value → Lists.Value → Except Error Lists.Value → Prop where
  | first {left right} : (∀ x, left ≠ .scalar (.float x)) →
      ChecksPair left right (.error (.floatEqArgument 1 left))
  | second {x right} : (∀ y, right ≠ .scalar (.float y)) →
      ChecksPair (.scalar (.float x)) right (.error (.floatEqArgument 2 right))
  | both {x y flag} : (flag = true ↔ Near x y) →
      ChecksPair (.scalar (.float x)) (.scalar (.float y)) (.ok (.scalar (.bool flag)))

end Silmaril.Languages.Starlark.Functions.Builtins.FloatEq
