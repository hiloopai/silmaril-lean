module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.Defs
public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples

public section

/-! # Two source regressions for implicit signature allocation

Both examples start from Wax bytes and use the production compiler with default
options. Both compile to binary and have a Core-only plain profile. Reading the
actual plain WAT produces a different type section from the resolver's, with
exact structural agreement in both directions after changing the allocation.
-/

namespace Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder.Examples

theorem simple_resolves (e f : Option String) :
    (Resolve.module_ {} (simpleTarget e f)).toOption.map (·.payload) =
      some (payload (simpleFields e f)) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.simple_resolves e f

theorem nested_resolves (e f x : Option String) :
    (Resolve.module_ {} (nestedTarget e f x)).toOption.map (·.payload) =
      some (payload (nestedFields e f)) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.nested_resolves e f x

/-- The text reader assigns the tag and function types 0 and 1. The resolver
assigns them 1 and 0. -/
theorem simple_readback : Regression simple (simpleFields (some "e") (some "f")) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.simple_readback

/-- The tag, function and block move from 0, 1, 2 to 2, 0, 1. -/
theorem nested_readback : Regression nested (nestedFields (some "e") (some "f")) :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.nested_readback

end Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder.Examples
