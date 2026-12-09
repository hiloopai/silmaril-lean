module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.OwnedPointer.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Shared.UniqueRef.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Product.Thms
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Sum.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.Packed CPS.Typing.Shared CPS.Typing.Shared.UniqueRef
open CPS.Typing.Shared.OwnedPointer
open Iris Iris.Std Iris.BI Iris.OFE Lifetime

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem later_own {n : Nat} {a b : PackedType GF} (h : typeDist2Later n a b)
    {m : Nat} (hm : m < n) (tid : NaInvPoolName) (vs : List Value) :
    DistLater m (a.own tid vs) (b.own tid vs) := by
  cases n with
  | zero => omega
  | succ n => exact fun k hk => h.2.1 tid vs k (by omega)

private theorem later_size {n : Nat} {a b : PackedType GF} (h : typeDist2Later n a b)
    {m : Nat} (hm : m < n) : a.size = b.size := by
  cases n with
  | zero => omega
  | succ n => exact h.1

private theorem delayed_sharing_dist {n : Nat} {a b : PackedType GF}
    (h : typeDist2Later n a b) (κ : Lft) (tid : NaInvPoolName) (l : Operational.Location) :
    delayedSharing a.toPointee κ tid l ≡{n}≡ delayedSharing b.toPointee κ tid l := by
  unfold delayedSharing
  refine intuitionistically_ne.ne (forall_ne fun F => forall_ne fun q => wand_ne.ne .rfl ?_)
  apply wand_ne.ne .rfl
  apply (step_fupdN_contractive (PROP := IProp GF) (E1 := F) (E2 := F \ ↑shrN) (n := 0)).distLater_dist
  intro m hm
  apply sep_ne.ne _ .rfl
  cases n with
  | zero => omega
  | succ n => exact (h.2.2 κ tid l).le (by omega)

private theorem own_ptr_own_dist {m : Nat} (allocation size : Nat) {P Q : Ownership GF}
    (near : ∀ tid values, DistLater m (P tid values) (Q tid values))
    (tid : NaInvPoolName) (vs : List Value) :
    Borrow.ownPtrOwnership allocation size P tid vs ≡{m}≡ Borrow.ownPtrOwnership allocation size Q tid vs := by
  unfold Borrow.ownPtrOwnership
  split
  · apply sep_ne.ne _ .rfl
    apply Contractive.distLater_dist (f := BIBase.later)
    intro k hk
    unfold ownedCells
    exact exists_ne fun values => sep_ne.ne .rfl (near tid values k hk)
  · exact .rfl

private theorem own_ptr_shr_dist {n : Nat} {a b : PackedType GF}
    (h : typeDist2Later n a b) (allocation : Nat) (κ : Lft) (tid : NaInvPoolName) (l : Operational.Location) :
    (packedOwnPtr allocation a).shared κ tid l ≡{n}≡ (packedOwnPtr allocation b).shared κ tid l := by
  change ownPtrShared a κ tid l ≡{n}≡ ownPtrShared b κ tid l
  unfold ownPtrShared
  exact exists_ne fun inner => sep_ne.ne .rfl (delayed_sharing_dist h κ tid inner)

private theorem own_ptr_guarded_own {n : Nat} {a b : PackedType GF} (h : typeDist2Later n a b)
    (allocation : Nat) (tid : NaInvPoolName) (vs : List Value) :
    DistLater n ((packedOwnPtr allocation a).own tid vs) ((packedOwnPtr allocation b).own tid vs) := by
  intro m hm
  change Borrow.ownPtrOwnership allocation a.size a.own tid vs ≡{m}≡
    Borrow.ownPtrOwnership allocation b.size b.own tid vs
  have equal : a.size = b.size := later_size h hm
  have comparison : Borrow.ownPtrOwnership allocation a.size a.own tid vs ≡{m}≡
      Borrow.ownPtrOwnership allocation a.size b.own tid vs :=
    own_ptr_own_dist allocation a.size (later_own h hm) tid vs
  exact comparison.trans (.of_eq (congrArg (fun size => Borrow.ownPtrOwnership allocation size b.own tid vs) equal))

theorem own_ptr_type_contractive (allocation : Nat) : TypeContractive (packedOwnPtr (GF := GF) allocation) := by
  intro n a b h
  unfold typeDist2
  change 1 = 1 ∧
    (∀ tid vs, DistLater n ((packedOwnPtr allocation a).own tid vs) ((packedOwnPtr allocation b).own tid vs)) ∧
    (∀ κ tid l, (packedOwnPtr allocation a).shared κ tid l ≡{n}≡ (packedOwnPtr allocation b).shared κ tid l)
  refine And.intro (Eq.refl 1) (And.intro ?_ ?_)
  · intro tid vs
    exact @own_ptr_guarded_own GF _ n a b h allocation tid vs
  · intro κ tid l
    exact @own_ptr_shr_dist GF _ n a b h allocation κ tid l

theorem uniq_ref_type_contractive (κ : Lft) : TypeContractive (packedUniqueRef (GF := GF) κ) := by
  intro n a b h
  unfold typeDist2
  change 1 = 1 ∧
    (∀ tid vs, DistLater n ((packedUniqueRef κ a).own tid vs) ((packedUniqueRef κ b).own tid vs)) ∧
    (∀ outer tid l, (packedUniqueRef κ a).shared outer tid l ≡{n}≡ (packedUniqueRef κ b).shared outer tid l)
  refine And.intro (Eq.refl 1) (And.intro ?_ ?_)
  · intro tid vs m hm
    change uniqOwnership κ a.own tid vs ≡{m}≡ uniqOwnership κ b.own tid vs
    unfold uniqOwnership
    split
    · unfold bor raw_bor
      refine exists_ne fun backing => sep_ne.ne .rfl (exists_ne fun i =>
        sep_ne.ne .rfl (exists_ne fun Q => sep_ne.ne ?_ .rfl))
      apply Contractive.distLater_dist (f := BIBase.later)
      intro k hk
      apply intuitionistically_ne.ne
      apply and_ne.ne
      · apply imp_ne.ne .rfl
        unfold ownedCells
        exact exists_ne fun values => sep_ne.ne .rfl (later_own h hm tid values k hk)
      · apply imp_ne.ne _ .rfl
        unfold ownedCells
        exact exists_ne fun values => sep_ne.ne .rfl (later_own h hm tid values k hk)
    · exact .rfl
  · intro outer tid l
    change uniqShared κ outer a.toPointee tid l ≡{n}≡ uniqShared κ outer b.toPointee tid l
    unfold uniqShared
    exact exists_ne fun inner => sep_ne.ne .rfl
      (delayed_sharing_dist h (lft_intersect κ outer) tid inner)

private theorem product2_dist {n : Nat} {a b c d : PackedType GF}
    (left : typeDist2 n a b) (right : typeDist2 n c d) :
    typeDist2 n (packedProduct2 a c) (packedProduct2 b d) := by
  refine ⟨by change a.size + c.size = b.size + d.size; rw [left.1, right.1], ?_, ?_⟩
  · intro tid vs m hm
    change product2Ownership a c tid vs ≡{m}≡ product2Ownership b d tid vs
    unfold product2Ownership
    exact exists_ne fun xs => exists_ne fun ys =>
      sep_ne.ne .rfl (sep_ne.ne (left.2.1 tid xs m hm) (right.2.1 tid ys m hm))
  · intro κ tid l
    change product2Shared a c κ tid l ≡{n}≡ product2Shared b d κ tid l
    unfold product2Shared
    rw [left.1]
    exact sep_ne.ne (left.2.2 κ tid l) (right.2.2 κ tid (l.shift b.size))

theorem product_type_dist {n : Nat} {a b : List (PackedType GF)}
    (h : List.Forall₂ (typeDist2 n) a b) : typeDist2 n (packedProduct a) (packedProduct b) := by
  induction h with
  | nil => exact dist_typeDist2 .rfl
  | cons head _ ih => exact product2_dist head ih

theorem sum_type_dist {n : Nat} {a b : List (PackedType GF)}
    (h : List.Forall₂ (typeDist2 n) a b) : typeDist2 n (packedSum a) (packedSum b) := by
  have size : sumPayloadSize a = sumPayloadSize b := by
    induction h with
    | nil => rfl
    | cons head _ ih =>
      simp only [sumPayloadSize, List.foldr_cons] at ih ⊢
      rw [head.1, ih]
  refine ⟨congrArg (1 + ·) size, ?_, ?_⟩
  · intro tid vs m hm
    change sumOwnership a tid vs ≡{m}≡ sumOwnership b tid vs
    unfold sumOwnership
    apply exists_ne
    intro tag
    have selected := h.getElem? tag
    cases ha : a[tag]? <;> cases hb : b[tag]? <;> simp only [ha, hb, Option.Forall₂] at selected ⊢
    · exact .rfl
    · rw [size]
      exact exists_ne fun payload => exists_ne fun _ => sep_ne.ne .rfl (sep_ne.ne .rfl (selected.2.1 tid payload m hm))
  · intro κ tid l
    change sumShared a κ tid l ≡{n}≡ sumShared b κ tid l
    unfold sumShared
    apply exists_ne
    intro tag
    have selected := h.getElem? tag
    cases ha : a[tag]? <;> cases hb : b[tag]? <;> simp only [ha, hb, Option.Forall₂] at selected ⊢
    · exact .rfl
    · rw [size, selected.1]
      exact sep_ne.ne .rfl (selected.2.2 κ tid (l.shift 1))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.Packed
