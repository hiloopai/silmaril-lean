module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BorrowedCaseClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.BorrowedCaseClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.BorrowedCaseClient Lifetime Iris.Std

private abbrev owner : Expr := .var "owner"
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 3))
private abbrev ownerSlot : Expr × Slot := (owner, .whole (.initialized outer))
private abbrev payloadPath : Expr := sumPayloadPath owner
private abbrev fieldPath : Expr := productOffsetPath payloadPath 0
private abbrev scope : List String := ["owner", "source", "frame", "return"]

private def recovery (long : Lft) : OwnedDerivation.Context :=
  [(owner, .blockedShared long outer), (owner, .blockedBox long outer), frame]

private abbrev shortened (short : Lft) : Expr × Slot := (owner, .shared short outer)

private abbrev sharedFrame (long short : Lft) : OwnedDerivation.Context :=
  shortened short :: recovery long

private theorem live_local (root long short : Lft) :
    CallLifetime [(short, [long]), (long, []), (root, [])] short :=
  .fromParents List.mem_cons_self (by
    intro parent member
    rcases List.mem_singleton.mp member with rfl
    exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp))

private theorem cleanup_derived (root long short : Lft)
    (distinct : intersectionKey long ≠ intersectionKey short) :
    Body "return" [(root, [])] scope (recovery long) cleanup [] [(short, [long]), (long, []), (root, [])] := by
  unfold cleanup
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock, recovery, distinct]
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock]
  apply Body.releaseShared (κ := long) (ty := outer) (.perm (.refl _))
  apply Body.delete (ty := .initialized outer) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 3) (by decide) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

private theorem payload_derived (root long short : Lft)
    (distinct : intersectionKey long ≠ intersectionKey short) :
    Body "return" [(root, [])] scope ((payloadPath, .shared short (.product fields)) :: sharedFrame long short)
      inspectPayload [] [(short, [long]), (long, []), (root, [])] := by
  let product : Expr × Slot := (payloadPath, .shared short (.product fields))
  have splitMerge : ContextIncl [(short, [long]), (long, []), (root, [])] []
      (product :: sharedFrame long short) (product :: sharedFrame long short) :=
    .trans (.frame (sharedFrame long short) (.splitShared payloadPath short fields))
      (.frame (sharedFrame long short) (.mergeShared payloadPath short fields (by simp [fields])))
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence]) splitMerge
  unfold inspectPayload
  have field : Extract fieldPath (.shared short tagged) (product :: sharedFrame long short) (product :: sharedFrame long short) :=
    .projectSharedProduct (.refl _) (.swap _ _ _)
  apply Body.caseBorrow .shared [(cleanup, .split)] (variants := [.unit])
    (.offset (.offset (.var (by decide)))) (live_local root long short) field rfl
  intro i ty e mode lookup arm
  cases i with
  | zero =>
    have same : ty = .unit := (Option.some.inj lookup).symm
    subst ty
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
    simp only [borrowCaseContext, BorrowKind.slot]
    apply Body.releaseShared (κ := short) (ty := .unit) (.perm (.refl _))
    apply Body.releaseShared (κ := short) (ty := .product fields) (.perm (.refl _))
    apply Body.releaseShared (κ := short) (ty := outer) (.perm (.refl _))
    exact cleanup_derived root long short distinct
  | succ i => simp at lookup

private theorem borrow_and_inspect_derived (root long : Lft) (atom : AtomicLft) :
    let short := lifetimeWithParents [long] atom
    Body "return" [(root, [])] scope [ownerSlot, frame] inspect [] [(short, [long]), (long, []), (root, [])] := by
  let short := lifetimeWithParents [long] atom
  let L : LocalCtx := [(short, [long]), (long, []), (root, [])]
  have distinct : intersectionKey long ≠ intersectionKey short := by
    intro equal
    apply caller_instantiations_distinct long atom
    simpa only [intersectionKey_spec] using congrArg ListPerm.ofList equal
  have longLive : CallLifetime L long :=
    .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  have shorter : LifetimeInclusion L [] short long :=
    .localParent List.mem_cons_self List.mem_cons_self
  have sharedInput : ContextIncl L [] [ownerSlot, frame] (sharedFrame long short) :=
    .trans (.frame [frame] (.borrow owner long outer))
      (.trans (.frame [(owner, .blockedBox long outer), frame] (.share owner long outer longLive))
        (.frame [(owner, .blockedBox long outer), frame] (.reborrowShared owner outer shorter)))
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence]) sharedInput
  unfold inspect
  apply Body.caseBorrow .shared [(inspectPayload, .split), (cleanup, .whole)] (variants := variants)
    (.var (by decide)) (live_local root long short) (.copyShared List.mem_cons_self) rfl
  intro i ty e mode lookup arm
  cases i with
  | zero =>
    have same : ty = .product fields := (Option.some.inj lookup).symm
    subst ty
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
    exact payload_derived root long short distinct
  | succ i =>
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
      simp only [borrowCaseContext, BorrowKind.slot]
      apply Body.releaseShared (κ := short) (ty := outer) (.perm (.refl _))
      apply Body.releaseShared (κ := short) (ty := outer) (.perm (.refl _))
      exact cleanup_derived root long short distinct
    | succ i => simp [variants] at lookup

theorem borrowed_case_client_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.new (n := 3) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.productContext (ProductContext.packUnit (p := .var "source") (ty := tagged)
    (frame := [frame]) (.refl _))
  apply Body.new (n := 2) (by decide)
  apply Body.sumMove (variants := variants) (tag := 0) (payload := .product fields)
    (by decide) (by decide) rfl (.refl _)
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
  apply Body.newLifetime []
  intro long
  apply Body.newLifetimeWithAtom [long]
  exact borrow_and_inspect_derived root long

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.BorrowedCaseClient
