module

public import Silmaril.Languages.Starlark.Functions.Builtins.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.FloatEq

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.FloatEq

open Lists

/-- Compare the exact bits (including signed zeros, infinities and NaNs). -/
theorem compare_iff (x y : UInt64) : compareBits x y = true ↔ Near x y :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.FloatEq.compare_iff x y

/-- The first non-float operand wins, with no integer coercion. -/
theorem pair_iff (left right : Lists.Value) (result : Except Error Lists.Value) :
    ChecksPair left right result ↔ pair left right = result :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.FloatEq.pair_iff left right result

end Silmaril.Languages.Starlark.Functions.Builtins.FloatEq
