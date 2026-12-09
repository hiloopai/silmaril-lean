module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.PackedType.FixpointEquivalence

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris

variable {GF : BundledGFunctors} [TypeG GF]

/-- Frozen [`fixpoint_proper`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L117-128).
The fixpoint induction uses contextual `eqtype` as its invariant, closed
under limits in both argument positions of subtyping. -/
theorem fixpoint_proper (E : ExternalCtx) (L : LocalCtx)
    (T₁ T₂ : PackedType GF → PackedType GF)
    (guard₁ : TypeContractive T₁) (guard₂ : TypeContractive T₂)
    (proper : ∀ a b, eqtype E L a b → eqtype E L (T₁ a) (T₂ b)) :
    eqtype E L (type_fixpoint T₁ guard₁) (type_fixpoint T₂ guard₂) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.fixpoint_proper E L T₁ T₂ guard₁ guard₂ proper

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
