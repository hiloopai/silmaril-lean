module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Function.Packed.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Function.Subtype

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing

open Iris Lifetime Packed

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [function subtyping and specialization](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/function.v#L153-242).
For each target instantiation, select the source instantiation. Under the
target's external assumptions, establish the source's requirements, convert
boxed arguments contravariantly in order, and convert the boxed return
covariantly at the unchanged call lifetime. -/
theorem fn_subtype_map {A B : Type} {n : Nat} (E : ExternalCtx) (L : LocalCtx)
    (source : B → FunctionParams GF n) (target : A → FunctionParams GF n) (select : A → B)
    (variance : ∀ x κ, let EE := E ++ (target x).external κ
      ExternalCtxSat (GF := GF) EE L ((source (select x)).external κ) ∧
        List.Forall₂ (subtype EE L) (target x).args.toList (source (select x)).args.toList ∧
        subtype EE L (source (select x)).result (target x).result) :
    subtype E L (packedFunction source) (packedFunction target) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.fn_subtype_map E L source target select variance

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing
