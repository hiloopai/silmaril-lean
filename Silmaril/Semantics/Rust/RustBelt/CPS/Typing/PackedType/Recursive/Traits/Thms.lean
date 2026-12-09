module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.PackedType.RecursiveTraits

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Iris Iris.OFE Lifetime Shared

variable {GF : BundledGFunctors} [TypeG GF]

/-- Both fields of frozen Copy are closed under limits of packed type chains. -/
theorem copy_limit_preserving : LimitPreserving (PackedCopy (GF := GF)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.copy_limit_preserving

theorem send_limit_preserving : LimitPreserving (Send (GF := GF)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.send_limit_preserving

theorem sync_limit_preserving : LimitPreserving (Sync (GF := GF)) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.sync_limit_preserving

/-- Frozen `ty_of_st_sync` (`type.v:516–520`) on the packed fractured layout.
The vector and its fractured borrow are preserved during thread transport. -/
theorem ty_of_st_sync (layout : FracturedCopyLayout GF)
    (send : Send (packPointee (copyLayoutSharing layout) layout.size layout.own_size)) :
    Sync (packPointee (copyLayoutSharing layout) layout.size layout.own_size) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.ty_of_st_sync layout send

/-- Frozen `shr_send` (`shr_bor.v:56–58`) uses the pointee's Sync evidence. -/
theorem shr_send (κ : Lft) (ty : PackedType GF) (sync : Sync ty) : Send (sharedRef κ ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.shr_send κ ty sync

theorem shr_sync (κ : Lft) (ty : PackedType GF) (sync : Sync ty) : Sync (sharedRef κ ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.shr_sync κ ty sync

/-- Frozen shared references are Copy by their simple-type interpretation
(`shr_bor.v:10–17`, `type.v:486–501`). -/
theorem shr_copy (κ : Lft) (ty : PackedType GF) : PackedCopy (sharedRef κ ty) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.shr_copy κ ty

/-- Frozen [`fixpoint_copy`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/typing/fixpoint.v#L49-66).
The body must be contractive and preserve Copy under a Copy assumption for
the recursive argument. -/
theorem fixpoint_copy (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (step : ∀ ty, PackedCopy ty → PackedCopy (T ty)) : PackedCopy (type_fixpoint T guard) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.fixpoint_copy T guard step

/-- Frozen `fixpoint_send` (`fixpoint.v:68–78`). -/
theorem fixpoint_send (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (step : ∀ ty, Send ty → Send (T ty)) : Send (type_fixpoint T guard) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.fixpoint_send T guard step

/-- Frozen `fixpoint_sync` (`fixpoint.v:80–90`). -/
theorem fixpoint_sync (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (step : ∀ ty, Sync ty → Sync (T ty)) : Sync (type_fixpoint T guard) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.fixpoint_sync T guard step

/-- Joint guarded induction for a Send body that uses self Sync. Sync has
its own preservation premise. Both traits are closed under OFE limits. -/
theorem fixpoint_send_sync (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (sendStep : ∀ ty, Send ty → Sync ty → Send (T ty))
    (syncStep : ∀ ty, Sync ty → Sync (T ty)) :
    Send (type_fixpoint T guard) ∧ Sync (type_fixpoint T guard) :=
  Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed.fixpoint_send_sync T guard sendStep syncStep

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
