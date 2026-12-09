module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringFormat.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringFormat

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- The independent format rules agree on the rendered bytes or first fault. -/
theorem formats_iff_formatQuery (heap : Heap) (template : Array UInt8) (args : Actual) (out : Except Error Lists.Value) :
    Formats heap template args out ↔ formatQuery heap template args = out :=
  Proofs.Languages.Starlark.Functions.Builtins.formats_iff_formatQuery heap template args out

/-- After argument preparation, format preserves the complete reached state. -/
theorem formatAt_eq_of_formats {template : Array UInt8} {args : Actual} {out : Except Error Lists.Value}
    (state : State) (ran : Formats state.heap template args out) :
    formatAt template args state = fromExcept out state := by
  rw [formatAt, (formats_iff_formatQuery ..).mp ran]

end Silmaril.Languages.Starlark.Functions.Builtins
