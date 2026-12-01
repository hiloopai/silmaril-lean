module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.BorrowClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

theorem borrowed_box_derived : MainDerivation "return" borrowedBoxBody := by
  intro parent
  unfold borrowedBoxBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro child
  apply Body.borrowBox (κ := child) (.var (by decide)) (.perm (List.Perm.swap _ _ _))
  apply Body.caseUnique (κ := child) (variants := [.unit]) [borrowedBoxCleanup]
    (.var (by decide)) (.fromParents List.mem_cons_self (by simp)) (.perm (.refl _)) rfl
  intro i payload e lookup arm
  cases i with
  | zero =>
    cases Option.some.inj arm
    apply Body.releaseUnique (κ := child) (.perm (.refl _))
    unfold borrowedBoxCleanup borrowedBoxCleanupAt
    apply Body.endLifetime
    simp [unblockContext, Slot.unblock]
    apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  | succ i => simp at lookup

theorem blocked_jump_derived : MainDerivation "return" blockedJumpBody := by
  intro parent
  unfold blockedJumpBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro child
  let current : LocalCtx := [(child, []), (parent, [])]
  let entryL : LocalCtx := [(parent, []), (child, [])]
  have reorder : LocalLifetimeIncl current entryL := .swap _ _ []
  let view : Slot := .unique child (.sum [.unit])
  let original : Slot := .blockedBox child (.sum [.unit])
  let frame : Slot := .whole (.uninit 2)
  apply Body.letCont (entryL := entryL) #v["original", "view", "keep"] #v[original, view, frame]
    (by decide) (by decide) (by simp)
  · simp [argumentContext, original, view, frame]
    apply Body.caseUnique (κ := child) (variants := [.unit]) [borrowedBoxCleanupAt (.var "original") (.var "keep")]
      (.var (by decide)) (.fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp))
      (.perm (.swap _ _ _)) rfl
    intro i payload e lookup arm
    cases i with
    | zero =>
      cases Option.some.inj arm
      apply Body.releaseUnique (κ := child) (.perm (.refl _))
      unfold borrowedBoxCleanupAt
      apply Body.lifetimeContext reorder.symm
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock]
      apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    | succ i => simp at lookup
  · apply Body.letCont (entryL := current) #v["first", "saved", "spare"] #v[view, original, frame]
      (by decide) (by decide) (by simp)
    · apply Body.jumpLocal #v["saved", "first", "spare"] (by simp) (by decide) List.mem_cons_self reorder
      simp [argumentContext, view, original, frame]
      exact .blocked (.swap _ _ _) (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
    · apply Body.borrowBox (κ := child) (.var (by decide)) (.perm (.swap _ _ _))
      apply Body.jumpLocal #v["owner", "owner", "frame"] (by simp) (by decide) List.mem_cons_self (.refl _)
      simp [argumentContext, view, original, frame]
      exact .cons (.perm (.refl _)) (.blocked (.refl _) (.cons (.perm (.refl _)) .nil))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
