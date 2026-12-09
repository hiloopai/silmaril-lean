module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.DeepPointerClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeepPointerClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.DeepPointerClient Lifetime Iris.Std

private abbrev outer : Expr := .var "outer"
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
private abbrev blocked (κ : Lft) : Expr × Slot := (outer, .blockedNestedBox κ original)
private abbrev scope : List String := ["outer", "middle", "initial", "leaf", "frame", "return"]

private theorem finish_derived (root long short : Lft)
    (distinct : intersectionKey long ≠ intersectionKey short) :
    Body "return" [(root, [])] ("value" :: "leafView" :: "middleView" :: scope)
      [blocked long, frame] finish [] [(short, [long]), (long, []), (root, [])] := by
  unfold finish
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock, distinct]
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock]
  apply Body.deref (.typedWhole middle) (by decide) (.var (by decide))
    (.moveWhole original.contents) (.perm (.refl _))
  apply Body.deref (.typedWhole leaf) (by decide) (.var (by decide))
    (.moveWhole (Contents.ofCore middle)) (.perm (.refl _))
  apply Body.delete (ty := .initialized .integer) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

private theorem inspect_derived (root long : Lft) (atom : AtomicLft) :
    let short := lifetimeWithParents [long] atom
    Body "return" [(root, [])] scope [(outer, .whole original.contents), frame]
      inspect [] [(short, [long]), (long, []), (root, [])] := by
  let short := lifetimeWithParents [long] atom
  let L : LocalCtx := [(short, [long]), (long, []), (root, [])]
  have distinct : intersectionKey long ≠ intersectionKey short := by
    intro equal
    apply caller_instantiations_distinct long atom
    simpa only [intersectionKey_spec] using congrArg ListPerm.ofList equal
  have longLive : CallLifetime L long :=
    .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  have shortLive : CallLifetime L short := .fromParents List.mem_cons_self (by
    intro p member
    rcases List.mem_singleton.mp member with rfl
    exact longLive)
  have bounds : LifetimeInclusion L [] short long := .localParent List.mem_cons_self List.mem_cons_self
  let targetMiddle : CoreType := .owned 1 (.layout widened)
  let target : CoreType := .owned 1 targetMiddle
  have sub : CoreSubtype L [] (.shared long original.type) (.shared short target) :=
    .shared bounds (.owned 1 (.owned 1 (.layout (.packUnit .integer))))
  have convert : ContextIncl L [] [(outer, .whole original.contents), frame]
      [(outer, BorrowKind.shared.coreSlot short target), blocked long, frame] :=
    .trans (.frame [frame] (.borrowNested outer long original))
      (.trans (.frame [blocked long, frame] (.shareNested outer long original longLive))
        (.frame [blocked long, frame] (.slot outer (.borrowedType .shared sub))))
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence]) convert
  unfold inspect
  apply Body.letInstr (.derefCoreOwner (ty := targetMiddle) .shared (.var (by decide)) shortLive)
    (by decide) (.cons (.perm (.refl _)) .nil)
  apply Body.letInstr (.derefCoreOwner (ty := .layout widened) .shared (.var (by decide)) shortLive)
    (by decide) (.cons (.perm (.refl _)) .nil)
  apply Body.deref (.layout widened rfl) (by decide) (.var (by decide)) (.copyShared short widened shortLive)
    (.perm (.refl _))
  apply Body.releaseValue (.perm (.refl _))
  apply Body.releaseShared (.perm (.refl _))
  exact finish_derived root long short distinct

theorem deep_pointer_client_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.intLiteral 37 (by decide)
  apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) (.initialized .integer) rfl)
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  apply Body.new (n := 1) (by decide)
  apply Body.assign (.typedWhole leaf) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) (Contents.ofCore middle) rfl)
    (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
  apply Body.new (n := 1) (by decide)
  apply Body.assign (.typedWhole middle) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) original.contents rfl)
    (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
  apply Body.newLifetime []
  intro long
  apply Body.newLifetimeWithAtom [long]
  exact inspect_derived root long

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeepPointerClient
