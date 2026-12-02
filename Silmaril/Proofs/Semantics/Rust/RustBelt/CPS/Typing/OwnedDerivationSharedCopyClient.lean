module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.SharedCopyClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SharedCopyClient

open Silmaril.Semantics.Rust.RustBelt
open Iris.Std
open CPS Typing OwnedDerivation OwnedDerivation.SharedCopyClient Lifetime

private abbrev place (x : String) := Expr.var x
private abbrev frame : Expr × Slot := (place "frame", .whole (.uninit 3))
private abbrev original : Expr × Slot := (place "owner", .whole (.initialized tagged))
private abbrev uninit (x : String) : Expr × Slot := (place x, .whole (.uninit 2))
private abbrev initialized (x : String) : Expr × Slot := (place x, .whole (.initialized tagged))
private abbrev view (x : String) (κ : Lft) : Expr × Slot := (place x, .shared κ tagged)
private abbrev blockedOwner (long : Lft) : Expr × Slot := (place "owner", .blockedBox long tagged)
private abbrev blockedView (short long : Lft) : Expr × Slot :=
  (place "owner", .blockedUnique short long tagged)

private abbrev initialScope : List String := ["second", "first", "owner", "frame", "return"]
private abbrev aliasScope : List String := "alias" :: initialScope

private theorem cleanup_derived (root long short : Lft) (distinct : intersectionKey long ≠ intersectionKey short) :
    Body "return" [(root, [])] aliasScope
      [initialized "second", view "alias" short, initialized "first", view "owner" short,
        blockedView short long, blockedOwner long, frame] cleanup [] [(short, [long]), (long, []), (root, [])] := by
  unfold cleanup
  apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.swap _ _ _))
  apply Body.releaseShared (κ := short) (ty := tagged) (.perm (.refl _))
  apply Body.releaseShared (κ := short) (ty := tagged) (.perm (.refl _))
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock, blockedView, blockedOwner, distinct]
  apply Body.releaseUnique (κ := long) (ty := tagged) (.perm (.refl _))
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock]
  apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 3) (by decide) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

private theorem copies_derived (root long : Lft) (atom : AtomicLft) :
    let short := lifetimeWithParents [long] atom
    Body "return" [(root, [])] initialScope [uninit "second", uninit "first", original, frame]
      copyTwice [] [(short, [long]), (long, []), (root, [])] := by
  let short := lifetimeWithParents [long] atom
  let L : LocalCtx := [(short, [long]), (long, []), (root, [])]
  have live : CallLifetime L short :=
    .fromParents List.mem_cons_self (by
      intro parent member
      rcases List.mem_singleton.mp member with rfl
      exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp))
  have distinct : intersectionKey long ≠ intersectionKey short := by
    intro equal
    apply caller_instantiations_distinct long atom
    simpa only [intersectionKey_spec] using congrArg ListPerm.ofList equal
  apply Body.borrowBox (p := place "owner") (κ := long) (ty := tagged) (.var (by decide))
    (.perm (List.perm_middle (l₁ := [uninit "second", uninit "first"]) (l₂ := [frame])))
  apply Body.shareReborrowed (short := short) (long := long) (.var (by decide))
    (.localParent (parents := [long]) List.mem_cons_self List.mem_cons_self) live (.perm (.refl _))
  unfold copyTwice
  apply Body.aliasShared (κ := short) (ty := tagged) (by decide) (.var (by decide)) List.mem_cons_self
  apply Body.copyShared (κ := short) (ty := tagged) (.var (by decide)) (.var (by decide)) live
  · exact .cons (.perm (List.perm_middle (l₁ := [view "alias" short, view "owner" short,
        blockedView short long, blockedOwner long, uninit "second"]) (l₂ := [frame])))
      (.cons (.perm (.swap _ _ _)) .nil)
  · apply Body.copyShared (κ := short) (ty := tagged) (.var (by decide)) (.var (by decide)) live
    · exact .cons (.perm (List.perm_middle (l₁ := [initialized "first", view "owner" short,
          view "alias" short, blockedView short long, blockedOwner long]) (l₂ := [frame])))
        (.cons (.perm (List.perm_middle (l₁ := [initialized "first", view "owner" short])
          (l₂ := [blockedView short long, blockedOwner long, frame]))) .nil)
    · exact cleanup_derived root long short distinct

theorem shared_copy_aliases_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.new (n := 3) (by decide)
  apply Body.new (n := 2) (by decide)
  apply Body.sumUnit (variants := variants) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro long
  apply Body.newLifetimeWithAtom [long]
  exact copies_derived root long

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SharedCopyClient
