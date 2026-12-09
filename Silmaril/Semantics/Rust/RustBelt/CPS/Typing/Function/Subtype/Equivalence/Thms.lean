module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Packed.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Function.Equivalence

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`fn_eqtype'`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L219-232)
with the exact `fn_params_rel` premises. Input equivalences are ordered
from target to source, and external clauses agree at each call lifetime. -/
theorem fn_eqtype {A : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (source target : A → FunctionParams GF n)
    (args : ∀ x, List.Forall₂ (eqtype E L) (target x).args.toList (source x).args.toList)
    (result : ∀ x, eqtype E L (source x).result (target x).result)
    (external : ∀ x call, (source x).external call = (target x).external call) :
    eqtype E L (packedFunction source) (packedFunction target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.fn_eqtype E L source target args result external

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
