module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.Defs
public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples

public section

/-! # Source regressions for implicit signature allocation

The examples start from Wax bytes and use the production compiler with default
options. The first two show a Core-only plain profile and compare against the
resolver. The explicit example reads back the compiled bytes. All three have
different type orders with structural agreement in both directions.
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

/-- The named type and its inline reuse stay at 0. The tag and last function
swap slots between the actual plain reader and the decoded production binary. -/
theorem explicit_readback : ExplicitRegression :=
  Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Examples.explicit_readback

end Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder.Examples
