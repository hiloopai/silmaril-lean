module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSource

@[expose] public section

/-! # A nested body's single-function module: the indirect-call side condition

`Source.module?` collects signature hints from a function body. A body token
`call_indirect` or `return_call_indirect` can contribute one, so the nested read-back assumes
none occurs (`NoIndirect`). Unlabelled single-result value blocks contribute none.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Formats.SExpEncoding

/-- No token is the atom `call_indirect` or `return_call_indirect`. -/
def NoIndirect (ts : List SExp) : Prop :=
  ∀ x ∈ ts, x ≠ .atom (.sym "call_indirect") ∧ x ≠ .atom (.sym "return_call_indirect")

end Silmaril.Wasm.Wax.Full.Decompile.Param
