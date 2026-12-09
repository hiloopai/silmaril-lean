module

public import Silmaril.Languages.Starlark.Lists.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.FloorDivisionZero

/-- Numeric pairs for which floor division reaches the zero check. In the
mixed integer/float case, a dividend conversion can fail before that check.
`Binary64.truth` is false for both signs of floating zero. -/
inductive Operands : Value → Value → Prop where
  | integers (left : Int) : Operands (.int left) (.int 0)
  | floats (left right : UInt64) : Binary64.truth right = false →
      Operands (.float left) (.float right)
  | intFloat (left : Int) (right coerced : UInt64) : coerceFloat left = .ok coerced →
      Binary64.truth right = false → Operands (.int left) (.float right)
  | floatInt (left : UInt64) : Operands (.float left) (.int 0)

end Silmaril.Languages.Starlark.Functions.FloorDivisionZero
