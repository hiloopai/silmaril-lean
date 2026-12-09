module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Packed.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`fn_params_rel`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L50-74).
The relation reverses the ordered input vector, preserves the result
direction, and compares the elaborated external contexts pointwise. -/
def FunctionParams.Rel {arity : Nat} (R : Packed.PackedType GF → Packed.PackedType GF → Prop)
    (source target : FunctionParams GF arity) : Prop :=
  List.Forall₂ R target.args.toList source.args.toList ∧
    R source.result target.result ∧ ∀ κ, source.external κ = target.external κ

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
