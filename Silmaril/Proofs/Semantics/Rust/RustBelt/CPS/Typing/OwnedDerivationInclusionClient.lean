module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InclusionClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InclusionClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.InclusionClient Lifetime
open Iris.Std

private abbrev owner : Expr := .var "owner"
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 3))
private abbrev original : Expr × Slot := (owner, .whole (.initialized sourceLayout))
private abbrev destination : Expr × Slot := (.var "destination", .whole (.uninit 2))
private abbrev blockedOwner (κ : Lft) : Expr × Slot := (owner, .blockedBox κ sourceLayout)
private abbrev convertedView (κ : Lft) : Expr × Slot := (owner, .shared κ targetLayout)

private theorem convert_context (root long short : Lft) :
    ContextIncl [(short, [long]), (long, []), (root, [])] [] [destination, original, frame]
      [destination, convertedView short, blockedOwner long, frame] := by
  have live : CallLifetime [(short, [long]), (long, []), (root, [])] long :=
    .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  have shorten : LifetimeInclusion [(short, [long]), (long, []), (root, [])] [] short long :=
    .localParent List.mem_cons_self List.mem_cons_self
  have payload : LayoutIncl sourceLayout targetLayout :=
    .sum (.cons (.packUnit .integer) (.cons (.refl .unit) .nil))
  apply ContextIncl.trans (U := [original, destination, frame]) (.perm (.swap _ _ _))
  apply ContextIncl.trans (.frame [destination, frame] (.borrow owner long sourceLayout))
  apply ContextIncl.trans (.frame [blockedOwner long, destination, frame] (.share owner long sourceLayout live))
  apply ContextIncl.trans (.frame [blockedOwner long, destination, frame] (.slot owner (.sharedCovariant shorten payload)))
  exact .perm (List.perm_middle (l₁ := [convertedView short, blockedOwner long]) (l₂ := [frame]))

private theorem copy_and_free_derived (root long : Lft) (atom : AtomicLft) :
    let short := lifetimeWithParents [long] atom
    Body "return" [(root, [])] ["destination", "payload", "owner", "frame", "return"]
      [destination, original, frame] copyAndFree [] [(short, [long]), (long, []), (root, [])] := by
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
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence])
    (convert_context root long short)
  unfold copyAndFree
  apply Body.memcpy (.var (by decide)) (.var (by decide))
    (.whole (.uninit 2) (.initialized targetLayout) rfl) (.copyShared short targetLayout live)
    (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
  apply Body.delete (ty := .initialized targetLayout) (by decide) (.perm (.refl _))
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence])
    (.frame [blockedOwner long, frame] (.drop (convertedView short)))
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock, distinct]
  apply Body.endLifetime
  simp [unblockContext, Slot.unblock]
  apply Body.delete (ty := .initialized sourceLayout) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 3) (by decide) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem inclusion_client_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.new (n := 3) (by decide)
  apply Body.new (n := 2) (by decide)
  apply Body.intLiteral 37 (by decide)
  apply Body.seqInstr
    (.sumAssign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (variants := sourceVariants) (tag := 0) rfl (.whole (.uninit 2) (.initialized sourceLayout) rfl))
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro long
  apply Body.newLifetimeWithAtom [long]
  exact copy_and_free_derived root long

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InclusionClient
