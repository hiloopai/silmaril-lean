module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.RecursiveTypeClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveTypeClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.RecursiveTypeClient Lifetime

private abbrev wrapper : Expr := .var "wrapper"
private abbrev node : Expr := .var "node"
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 3))
private abbrev blocked (κ : Lft) : Expr × Slot := (wrapper, .blockedNestedBox κ stored)

private theorem finish_derived (root κ : Lft) :
    Body "return" [(root, [])] ["view", "wrapper", "node", "frame", "return"]
      [(.var "view", BorrowKind.shared.coreSlot κ listType), blocked κ, frame] finish [] [(κ, []), (root, [])] := by
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence])
    (.trans (.frame [blocked κ, frame]
      (.slot (.var "view") (.borrowedType .shared (.shared (.refl κ) (.unfoldRec listBody list_guarded)))))
      (.frame [blocked κ, frame] (.drop (.var "view", BorrowKind.shared.coreSlot κ listUnfolded))))
  unfold finish
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock]
  apply Body.deref (.typedWhole listType) (by decide) (.var (by decide))
    (.moveWhole stored.contents) (.perm (.refl _))
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence])
    (.frame [(wrapper, .whole (.uninit 1)), frame]
      (.slot (.var "recovered") (.wholeType (.unfoldRec listBody list_guarded))))
  apply Body.delete (ty := Contents.ofCore listUnfolded) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 3) (by decide) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem recursive_type_client_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.new (n := 3) (by decide)
  apply Body.new (n := 2) (by decide)
  apply Body.seqInstr (.coreSumUnit (.var (by decide)) (tag := 0)
    (variants := [.layout .unit, .owned 2 listType]) rfl
    (.whole (.uninit 2) (Contents.ofCore listUnfolded) rfl)) (.cons (.perm (.refl _)) .nil)
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence])
    (.frame [frame] (.slot node (.wholeType (.foldRec listBody list_guarded))))
  apply Body.new (n := 1) (by decide)
  apply Body.assign (.typedWhole listType) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) stored.contents rfl)
    (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
  apply Body.newLifetime []
  intro κ
  have alive : CallLifetime [(κ, []), (root, [])] κ := .fromParents List.mem_cons_self (by simp)
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence])
    (.trans (.frame [frame] (.borrowNested wrapper κ stored))
      (.frame [blocked κ, frame] (.shareNested wrapper κ stored alive)))
  apply Body.letInstr (.derefCoreOwner (ty := listType) .shared (.var (by decide)) alive)
    (by decide) (.cons (.perm (.refl _)) .nil)
  exact finish_derived root κ

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveTypeClient
