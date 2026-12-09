module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Contractive.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Function.Contractive

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Iris.OFE Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`fn_type_contractive`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L76-108).
Compare the boxed inputs and singleton result continuation of the same
guarded CPS body. The packed function has width one, and its fractured
shared interpretation compares the same heap vector at the full index. -/
theorem fn_type_contractive {A : Type} {arity index : Nat}
    {source target : A → FunctionParams GF arity}
    (near : ∀ x, FunctionParams.Rel (typeDist2Later index) (source x) (target x)) :
    typeDist2 index (packedFunction source) (packedFunction target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.fn_type_contractive near

/-- Frozen [`fn_ne`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L110-119)
for the ordinary packed type metric. -/
theorem fn_type_ne {A : Type} {arity index : Nat}
    {source target : A → FunctionParams GF arity}
    (near : ∀ x, FunctionParams.Rel (fun a b => a ≡{index}≡ b) (source x) (target x)) :
    packedFunction source ≡{index}≡ packedFunction target :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.fn_type_ne near

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
