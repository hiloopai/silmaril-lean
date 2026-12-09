module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.NestedPointerClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.NestedPointerClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.NestedPointerClient Lifetime Iris.Std

private abbrev wrapper : Expr := .var "wrapper"
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
private abbrev blocked (κ : Lft) : Expr × Slot := (wrapper, .blockedNestedBox κ inner)
private abbrev scope : List String := ["wrapper", "initial", "data", "frame", "return"]

private theorem cleanup_derived (root κ : Lft) {locals : List String}
    (names : ∀ name ∈ ["wrapper", "frame", "return"], name ∈ locals)
    (fresh : "recovered" ∉ locals) (unitFresh : "unit" ∉ locals) :
    Body "return" [(root, [])] locals [blocked κ, frame] cleanup [] [(κ, []), (root, [])] := by
  have wrapperBound := names "wrapper" (by decide)
  have frameBound := names "frame" (by decide)
  have retBound := names "return" (by decide)
  unfold cleanup
  apply Body.endLifetime
  simp only [unblockContext, List.map_cons, List.map_nil, Slot.unblock]
  apply Body.deref (.ownedWhole .integer) fresh (.var wrapperBound)
    (.moveWhole (.ownedPointer 1 .integer)) (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (List.mem_cons_of_mem _ wrapperBound) (.perm (.swap _ _ _))
  apply Body.delete (ty := .initialized .integer) List.mem_cons_self (.perm (.refl _))
  apply Body.delete (ty := .uninit 2) (List.mem_cons_of_mem _ frameBound) (.perm (.refl _))
  apply Body.new (n := 0) (by simpa using unitFresh)
  exact Body.jump (ty := .uninit 0) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ retBound))
    List.mem_cons_self (.inr rfl) (.refl _)

private theorem view_derived (kind : BorrowKind) (root κ : Lft) {L : LocalCtx}
    {rest : OwnedDerivation.Context} {next : Expr} (live : CallLifetime L κ)
    (writeTail : Body "return" [(root, [])] ("replacement" :: "view" :: scope) rest next [] L)
    (readTail : Body "return" [(root, [])] ("value" :: "view" :: scope) rest next [] L) :
    Body "return" [(root, [])] ("view" :: scope)
      ((.var "view", kind.slot κ .integer) :: rest) (useView next kind) [] L := by
  cases kind with
  | unique =>
    unfold useView
    apply Body.intLiteral 42 (by decide)
    apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide)) (.unique κ .integer live)
      (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
    exact Body.releaseUnique (.perm (.refl _)) writeTail
  | shared =>
    unfold useView
    apply Body.deref (.layout .integer rfl) (by decide) (.var (by decide)) (.copyShared κ .integer live)
      (.perm (.refl _))
    apply Body.releaseValue (.perm (.refl _))
    exact Body.releaseShared (.perm (.refl _)) readTail

private theorem initialize_derived (root : Lft) {next : Expr}
    (tail : Body "return" [(root, [])] scope
      [(wrapper, .whole (.uninit 1)), (.var "data", .whole (.initialized .integer)), frame] next) :
    Body "return" [(root, [])] ["return"] [] (allocateOperands next) := by
  unfold allocateOperands
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.intLiteral 37 (by decide)
  apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) (.initialized .integer) rfl)
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  exact Body.new (n := 1) (by decide) tail

theorem nested_pointer_client_derived (kind : BorrowKind) : MainDerivation "return" (body kind) := by
  intro root
  unfold body
  apply initialize_derived root
  apply Body.assign (.ownedWhole .integer) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) inner.contents rfl)
    (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
  apply Body.newLifetime []
  intro κ
  let L : LocalCtx := [(κ, []), (root, [])]
  have live : CallLifetime L κ := .fromParents List.mem_cons_self (by simp)
  have convert : ContextIncl L [] [(wrapper, .whole inner.contents), frame]
      [(wrapper, kind.nestedSlot κ inner), blocked κ, frame] := by
    apply ContextIncl.trans (.frame [frame] (.borrowNested wrapper κ inner))
    cases kind with
    | unique => exact .perm (.refl _)
    | shared => exact .frame [blocked κ, frame] (.shareNested wrapper κ inner live)
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence]) convert
  apply Body.letInstr (.derefBorrowedOwner kind (.var (by decide)) live) (by decide)
    (.cons (.perm (.refl _) (by cases kind <;> rfl)) .nil)
  exact view_derived kind root κ live
    (cleanup_derived root κ (by decide) (by decide) (by decide))
    (cleanup_derived root κ (by decide) (by decide) (by decide))

private abbrev blockedData (long : Lft) : Expr × Slot := (.var "data", .blockedBox long .integer)

private theorem cleanup_unique_derived (root long short : Lft) {locals : List String}
    (distinct : intersectionKey long ≠ intersectionKey short)
    (names : ∀ name ∈ ["wrapper", "data", "frame", "return"], name ∈ locals)
    (fresh : "recovered" ∉ locals) (unitFresh : "unit" ∉ locals) :
    Body "return" [(root, [])] locals
      [(wrapper, .blockedNestedBox short (.unique long .integer)), blockedData long, frame] cleanupUnique
      [] [(short, [long]), (long, []), (root, [])] := by
  have wrapperBound := names "wrapper" (by decide)
  have dataBound := names "data" (by decide)
  have frameBound := names "frame" (by decide)
  have retBound := names "return" (by decide)
  unfold cleanupUnique
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock, distinct]
  apply Body.deref (.unique long .integer) fresh (.var wrapperBound)
    (.moveWhole (.unique long .integer)) (.perm (.refl _))
  apply Body.releaseUnique (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (List.mem_cons_of_mem _ wrapperBound) (.perm (.refl _))
  apply Body.endLifetime
  simp only [unblockContext, List.map_cons, List.map_nil, Slot.unblock]
  apply Body.delete (ty := .initialized .integer) (List.mem_cons_of_mem _ dataBound) (.perm (.refl _))
  apply Body.delete (ty := .uninit 2) (List.mem_cons_of_mem _ frameBound) (.perm (.refl _))
  apply Body.new (n := 0) (by simpa using unitFresh)
  exact Body.jump (ty := .uninit 0) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ retBound))
    List.mem_cons_self (.inr rfl) (.refl _)

theorem nested_unique_client_derived (kind : BorrowKind) : MainDerivation "return" (bodyUnique kind) := by
  intro root
  unfold bodyUnique
  apply initialize_derived root
  apply Body.newLifetime []
  intro long
  apply Body.borrowBox (p := .var "data") (κ := long) (ty := .integer)
    (.var (by decide)) (.perm (.swap _ _ _))
  apply Body.assign (.unique long .integer) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) (.unique long .integer) rfl)
    (.cons (.perm (List.perm_middle (l₁ := [(.var "data", .unique long .integer), blockedData long])
      (l₂ := [frame]))) (.cons (.perm (.refl _)) .nil))
  apply Body.newLifetimeWithAtom [long]
  intro atom
  let short := lifetimeWithParents [long] atom
  let L : LocalCtx := [(short, [long]), (long, []), (root, [])]
  have distinct : intersectionKey long ≠ intersectionKey short := by
    intro equal
    apply caller_instantiations_distinct long atom
    simpa only [intersectionKey_spec] using congrArg ListPerm.ofList equal
  have live : CallLifetime L short :=
    .fromParents List.mem_cons_self (by
      intro parent member
      rcases List.mem_singleton.mp member with rfl
      exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp))
  have incl : LifetimeInclusion L [] short long := .localParent List.mem_cons_self List.mem_cons_self
  let pointer : NestedPointer := .unique long .integer
  let keep : OwnedDerivation.Context := [(wrapper, .blockedNestedBox short pointer), blockedData long, frame]
  have convert : ContextIncl L [] [(wrapper, .whole pointer.contents), blockedData long, frame]
      ((wrapper, kind.nestedSlot short pointer) :: keep) := by
    apply ContextIncl.trans (.frame [blockedData long, frame] (.borrowNested wrapper short pointer))
    cases kind with
    | unique => exact .perm (.refl _)
    | shared => exact .frame keep (.shareNested wrapper short pointer live)
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence]) convert
  apply Body.letInstr (.derefBorrowedUnique kind (.var (by decide)) live incl) (by decide)
    (.cons (.perm (.refl _) (by cases kind <;> rfl)) .nil)
  exact view_derived kind root short live
    (cleanup_unique_derived root long short distinct (by decide) (by decide) (by decide))
    (cleanup_unique_derived root long short distinct (by decide) (by decide) (by decide))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.NestedPointerClient
