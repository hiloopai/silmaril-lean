module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Traits.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Cell.Copy.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Packed
open Iris Iris.Std Iris.BI Iris.OFE Lifetime Shared
open Operational (Location)

variable {GF : BundledGFunctors} [G : TypeG GF]
local bi (IProp GF)

private noncomputable def copyAccess (κ : Lft) (tid : NaInvPoolName) (l : Location)
    (q : Qp) (E F : CoPset) (ty : PackedType GF) : IProp GF :=
  iprop(lftCtx -∗ ty.shared κ tid l -∗ NonAtomicInvariant.own tid F -∗
    lft_tok G.atomicName q κ ={E}=∗
      ∃ r : Qp, NonAtomicInvariant.own tid (F \ shrLocsE l ty.size) ∗
        (▷ copyCellsAt ty.own l r tid) ∗
        (NonAtomicInvariant.own tid (F \ shrLocsE l ty.size) -∗
          (▷ copyCellsAt ty.own l r tid) ={E}=∗
            NonAtomicInvariant.own tid F ∗ lft_tok G.atomicName q κ))

private theorem copy_access_ne (κ : Lft) (tid : NaInvPoolName) (l : Location)
    (q : Qp) (E F : CoPset) : NonExpansive (copyAccess (GF := GF) κ tid l q E F) := by
  constructor
  intro n a b near
  unfold copyAccess
  rw [size_dist near]
  refine wand_ne.ne .rfl (wand_ne.ne ((shared_ne κ tid l).ne near)
    (wand_ne.ne .rfl (wand_ne.ne .rfl ?_)))
  have loan (r : Qp) :
      iprop(▷ copyCellsAt a.own l r tid) ≡{n}≡ iprop(▷ copyCellsAt b.own l r tid) :=
    later_ne.ne (exists_ne fun vs => sep_ne.ne .rfl ((own_ne tid vs).ne near))
  exact BIFUpdate.ne.ne (exists_ne fun r : Qp =>
    sep_ne.ne .rfl (sep_ne.ne (loan r)
      (wand_ne.ne .rfl (wand_ne.ne (loan r) (BIFUpdate.ne.ne .rfl)))))

theorem copy_limit_preserving : LimitPreserving (PackedCopy (GF := GF)) := by
  refine LimitPreserving.ext (P := fun ty : PackedType GF => OwnershipCopy ty.own ∧
    ∀ κ tid l q E F, ↑lftN ∪ ↑shrN ⊆ E → shrLocsE l (ty.size + 1) ⊆ F →
      ⊢ copyAccess κ tid l q E F ty) ?_ ?_
  · exact ⟨fun ⟨own, access⟩ => ⟨own, access⟩, fun h => ⟨h.1, h.2⟩⟩
  refine .and ?_ ?_
  · unfold OwnershipCopy
    exact .forall _ fun tid => .forall _ fun vs =>
      limitPreserving_persistent (fun ty : PackedType GF => ty.own tid vs)
  · refine .forall _ fun κ => .forall _ fun tid => .forall _ fun l =>
      .forall _ fun q => .forall _ fun E => .forall _ fun F => .forall _ fun _ => ?_
    refine LimitPreserving.impl (fun ty : PackedType GF => shrLocsE l (ty.size + 1) ⊆ F) _ ?_ ?_
    · intro a b near pool
      rwa [← size_dist near]
    · letI := copy_access_ne (GF := GF) κ tid l q E F
      exact limitPreserving_emp_valid _

theorem shr_copy (κ : Lft) (ty : PackedType GF) : PackedCopy (sharedRef κ ty) := by
  have persistent : OwnershipCopy (sharedRef κ ty).own := by
    intro tid vs
    change Persistent (shrOwnership (ty.shared κ) tid vs)
    letI (l : Location) := ty.toPointee.shared_persistent κ tid l
    unfold shrOwnership
    split <;> infer_instance
  exact packed_copy_of_layout ⟨1, (sharedRef κ ty).own, owned_size (sharedRef κ ty), persistent⟩

theorem send_limit_preserving : LimitPreserving (Send (GF := GF)) := by
  unfold Send
  refine .forall _ fun sender => .forall _ fun receiver => .forall _ fun vs => ?_
  exact LimitPreserving.entails (fun ty : PackedType GF => ty.own sender vs)
    (fun ty => ty.own receiver vs)

theorem sync_limit_preserving : LimitPreserving (Sync (GF := GF)) := by
  unfold Sync
  refine .forall _ fun κ => .forall _ fun sender => .forall _ fun receiver => .forall _ fun l => ?_
  exact LimitPreserving.entails (fun ty : PackedType GF => ty.shared κ sender l)
    (fun ty => ty.shared κ receiver l)

theorem ty_of_st_sync (layout : FracturedCopyLayout GF)
    (send : Send (packPointee (copyLayoutSharing layout) layout.size layout.own_size)) :
    Sync (packPointee (copyLayoutSharing layout) layout.size layout.own_size) := by
  intro κ sender receiver l
  change fracturedShared layout.own κ sender l ⊢ fracturedShared layout.own κ receiver l
  unfold fracturedShared
  iintro ⟨%vs, Hcells, Hown⟩
  iexists vs
  iframe Hcells
  inext
  have move : layout.own sender vs ⊢ layout.own receiver vs := send sender receiver vs
  iapply move $$ Hown

theorem shr_send (κ : Lft) (ty : PackedType GF) (sync : Sync ty) : Send (sharedRef κ ty) := by
  intro sender receiver vs
  change shrOwnership (ty.shared κ) sender vs ⊢ shrOwnership (ty.shared κ) receiver vs
  unfold shrOwnership
  split
  · exact sync κ sender receiver _
  · exact .rfl

theorem shr_sync (κ : Lft) (ty : PackedType GF) (sync : Sync ty) : Sync (sharedRef κ ty) := by
  unfold sharedRef sharedReference
  apply ty_of_st_sync
  exact shr_send κ ty sync

theorem bool_send : Send (boolPacked (GF := GF)) :=
  fun _ _ _ => .rfl

theorem bool_sync : Sync (boolPacked (GF := GF)) :=
  ty_of_st_sync boolLayout bool_send

private theorem fixpoint_trait (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (trait : PackedType GF → Prop) (seed : trait boolPacked)
    (step : ∀ ty, trait ty → trait (T ty)) (complete : LimitPreserving trait) :
    trait (type_fixpoint T guard) := by
  letI : Inhabited (PackedType GF) := ⟨boolPacked⟩
  letI : Contractive (Nat.repeat T 2) := type_2_contractive guard
  exact fixpointK_ind 2 T trait (fun _ _ eq h => eq ▸ h) boolPacked seed step complete

theorem fixpoint_copy (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (step : ∀ ty, PackedCopy ty → PackedCopy (T ty)) : PackedCopy (type_fixpoint T guard) :=
  fixpoint_trait T guard PackedCopy (packed_copy_of_layout boolLayout) step copy_limit_preserving

theorem fixpoint_send (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (step : ∀ ty, Send ty → Send (T ty)) : Send (type_fixpoint T guard) :=
  fixpoint_trait T guard Send bool_send step send_limit_preserving

theorem fixpoint_sync (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (step : ∀ ty, Sync ty → Sync (T ty)) : Sync (type_fixpoint T guard) :=
  fixpoint_trait T guard Sync bool_sync step sync_limit_preserving

theorem fixpoint_send_sync (T : PackedType GF → PackedType GF) (guard : TypeContractive T)
    (sendStep : ∀ ty, Send ty → Sync ty → Send (T ty))
    (syncStep : ∀ ty, Sync ty → Sync (T ty)) :
    Send (type_fixpoint T guard) ∧ Sync (type_fixpoint T guard) :=
  fixpoint_trait T guard (fun ty => Send ty ∧ Sync ty) ⟨bool_send, bool_sync⟩
    (fun ty h => ⟨sendStep ty h.1 h.2, syncStep ty h.2⟩)
    (LimitPreserving.and send_limit_preserving sync_limit_preserving)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
