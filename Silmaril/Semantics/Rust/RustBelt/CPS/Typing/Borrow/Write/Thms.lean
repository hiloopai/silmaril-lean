module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.Write

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow

open Iris Iris.BI Packed

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- The ownership-level instance of frozen `write_own`. A sized old
interpretation suffices to lend the vector while retaining slice freeability. -/
theorem write_own_sized (E : ExternalCtx) (L : LocalCtx) (n size : Nat)
    (before after : Ownership GF) (sized : OwnershipHasSize before size) :
    ⊢ typedWrite E L (ownPtrOwnership n size before) size after (ownPtrOwnership n size after) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.write_own_sized E L n size before after sized

/-- Frozen [`write_own`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L221-227).
A same-width write lends the full field vector and retains the field's freeability at denominator `n`. -/
theorem write_own (E : ExternalCtx) (L : LocalCtx) (n : Nat) (before after : PackedType GF)
    (size : after.size = before.size) :
    ⊢ typedWrite E L (ownPtrOwnership n before.size before.own) after.size after.own
      (ownPtrOwnership n after.size after.own) :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Borrow.write_own E L n before after size

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Borrow
