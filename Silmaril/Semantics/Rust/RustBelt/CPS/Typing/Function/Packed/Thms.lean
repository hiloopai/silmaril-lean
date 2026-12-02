module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Packed.Defs

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.BI

/-- Frozen [`fn_send`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L47-48).
Function ownership is independent of the thread index. -/
theorem function_ownership_send {GF : BundledGFunctors} [TypeG GF] {A : Type} {n : Nat}
    (fp : A → FunctionParams GF n) (sender receiver : NaInvPoolName) (vs : List Value) :
    functionOwnership fp sender vs ⊢ functionOwnership fp receiver vs := .rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
