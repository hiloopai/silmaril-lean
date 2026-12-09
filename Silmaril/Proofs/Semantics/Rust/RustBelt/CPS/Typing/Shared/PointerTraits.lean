module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared
open Shared.OwnedPointer Shared.UniqueRef
open Iris Iris.Std Iris.BI Lifetime
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private theorem owned_cells_send (ty : PackedType GF) (send : Send ty) (l : Location)
    (source receiver : NaInvPoolName) :
    ownedCells l ty.own source ⊢ ownedCells l ty.own receiver := by
  unfold ownedCells
  iintro ⟨%vs, Hcells, Hown⟩
  iexists vs
  iframe Hcells
  iapply (send source receiver vs) $$ Hown

theorem delayed_sharing_sync (ty : PackedType GF) (sync : Sync ty) (κ : Lft)
    (source receiver : NaInvPoolName) (l : Location) :
    delayedSharing ty.toPointee κ source l ⊢ delayedSharing ty.toPointee κ receiver l := by
  unfold delayedSharing
  have shared : ty.toPointee.shared = ty.shared := rfl
  simp only [shared]
  iintro #Haccess !> %F %q %guard Htok
  imod Haccess $$ %F %q %guard Htok with Hstep
  imodintro
  inext
  imod Hstep with ⟨Hshared, Htok⟩
  imodintro
  iframe Htok
  iapply (sync κ source receiver l) $$ Hshared

theorem own_send (n : Nat) (ty : PackedType GF) (send : Send ty) : Send (packedOwnPtr n ty) := by
  intro source receiver vs
  change Borrow.ownPtrOwnership n ty.size ty.own source vs ⊢
    Borrow.ownPtrOwnership n ty.size ty.own receiver vs
  unfold Borrow.ownPtrOwnership
  split
  · iintro ⟨Hcells, Hfree⟩
    iframe Hfree
    inext
    iapply owned_cells_send ty send _ source receiver $$ Hcells
  · exact .rfl

theorem own_sync (n : Nat) (ty : PackedType GF) (sync : Sync ty) : Sync (packedOwnPtr n ty) := by
  intro κ source receiver l
  change ownPtrShared ty κ source l ⊢ ownPtrShared ty κ receiver l
  unfold ownPtrShared
  iintro ⟨%inner, Hcells, Hsharing⟩
  iexists inner
  iframe Hcells
  iapply delayed_sharing_sync ty sync κ source receiver inner $$ Hsharing

theorem uniq_send (κ : Lft) (ty : PackedType GF) (send : Send ty) : Send (packedUniqueRef κ ty) := by
  intro source receiver vs
  change uniqOwnership κ ty.own source vs ⊢ uniqOwnership κ ty.own receiver vs
  unfold uniqOwnership
  split
  · iintro Hloan
    iapply bor_iff κ _ _ $$ [] Hloan
    inext
    imodintro
    isplit
    · iintro Hcells
      iapply owned_cells_send ty send _ source receiver $$ Hcells
    · iintro Hcells
      iapply owned_cells_send ty send _ receiver source $$ Hcells
  · exact .rfl

theorem uniq_sync (κ : Lft) (ty : PackedType GF) (sync : Sync ty) : Sync (packedUniqueRef κ ty) := by
  intro outer source receiver l
  change uniqShared κ outer ty.toPointee source l ⊢ uniqShared κ outer ty.toPointee receiver l
  unfold uniqShared
  iintro ⟨%inner, Hcells, Hsharing⟩
  iexists inner
  iframe Hcells
  iapply delayed_sharing_sync ty sync (lft_intersect κ outer) source receiver inner $$ Hsharing

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Shared
