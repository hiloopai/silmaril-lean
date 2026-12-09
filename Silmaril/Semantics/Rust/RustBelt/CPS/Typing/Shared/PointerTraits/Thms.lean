module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.PointerTraits

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Iris Iris.BI Lifetime Packed OwnedPointer UniqueRef
open Operational (Location)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

/-- Transport the delayed shared predicate at the same lifetime, address,
mask and token fraction. Both pointer Sync rules use this step. -/
theorem delayed_sharing_sync (ty : PackedType GF) (sync : Sync ty) (κ : Lft)
    (source receiver : NaInvPoolName) (l : Location) :
    delayedSharing ty.toPointee κ source l ⊢ delayedSharing ty.toPointee κ receiver l :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.delayed_sharing_sync ty sync κ source receiver l

/-- Frozen [own_send](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L131-137).
Keep the points-to vector and the delayed freeability resource. -/
theorem own_send (n : Nat) (ty : PackedType GF) (send : Send ty) : Send (packedOwnPtr n ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.own_send n ty send

/-- Frozen [own_sync](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/own.v#L139-146).
Keep the fractured loan of the pointer cell. -/
theorem own_sync (n : Nat) (ty : PackedType GF) (sync : Sync ty) : Sync (packedOwnPtr n ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.own_sync n ty sync

theorem box_send (ty : PackedType GF) (send : Send ty) : Send (packedBox ty) :=
  own_send ty.size ty send

theorem box_sync (ty : PackedType GF) (sync : Sync ty) : Sync (packedBox ty) :=
  own_sync ty.size ty sync

/-- Frozen [uniq_send](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L81-87).
The guarded payload equivalence uses Send in both thread directions at
the original borrow index. -/
theorem uniq_send (κ : Lft) (ty : PackedType GF) (send : Send ty) : Send (packedUniqueRef κ ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.uniq_send κ ty send

/-- Frozen [uniq_sync](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/uniq_bor.v#L89-96).
The shared arm keeps the fractured loan and uses the same intersection
of the unique and shared lifetimes for delayed access. -/
theorem uniq_sync (κ : Lft) (ty : PackedType GF) (sync : Sync ty) : Sync (packedUniqueRef κ ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared.uniq_sync κ ty sync

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared
