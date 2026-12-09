module

public import Silmaril.Languages.Starlark.Binary64.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

inductive TruncationError where
  | infinity | nan
  deriving DecidableEq, BEq, Repr

/-- The exact dyadic observation counts units of 2⁻¹⁰⁷⁴. Divide its
magnitude before restoring the sign to truncate toward zero. -/
def truncateUnits (units : Int) : Int :=
  signedUnits (decide (units < 0)) (units.natAbs / 2 ^ 1074)

def truncateInt (bits : UInt64) : Except TruncationError Int :=
  match decode bits with
  | .finite units => .ok (truncateUnits units)
  | .negativeInfinity | .positiveInfinity => .error .infinity
  | .nan => .error .nan

end Silmaril.Languages.Starlark.Binary64
