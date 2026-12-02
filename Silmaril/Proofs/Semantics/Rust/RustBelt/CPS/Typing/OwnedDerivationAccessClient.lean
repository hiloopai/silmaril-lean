module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.AccessClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.AccessClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.AccessClient Lifetime

private abbrev donor : Expr × Slot := (.var "donor", .whole (.initialized tagged))
private abbrev target : Expr × Slot := (.var "target", .whole (.initialized tagged))
private abbrev dest : Expr × Slot := (.var "dest", .whole (.uninit 1))
private abbrev item : Expr × Slot := (.var "item", .value tagged)
private abbrev unique (κ : Lft) : Expr × Slot := (.var "target", .unique κ tagged)
private abbrev blocked (κ : Lft) : Expr × Slot := (.var "target", .blockedBox κ tagged)
private abbrev scope : List String := ["dest", "donor", "target", "return"]

private theorem access_derived (root κ : Lft) :
    Body "return" [(root, [])] scope [dest, donor, target] access [] [(κ, []), (root, [])] := by
  let L : LocalCtx := [(κ, []), (root, [])]
  have live : CallLifetime L κ := .fromParents List.mem_cons_self (by simp)
  apply Body.borrowBox (p := .var "target") (κ := κ) (ty := tagged) (.var (by decide))
    (.perm (List.perm_middle (l₁ := [dest, donor]) (l₂ := [])))
  unfold access
  apply Body.deref (.layout tagged rfl) (by decide) (.var (by decide)) (.copyWhole tagged)
    (.perm (List.perm_middle (l₁ := [unique κ, blocked κ, dest]) (l₂ := [])))
  apply Body.assign (.layout tagged rfl) (.var (by decide)) (.var (by decide)) (.unique κ tagged live)
  · exact .cons (.perm (List.perm_middle (l₁ := [item, donor]) (l₂ := [blocked κ, dest])))
      (.cons (.perm (.refl _)) .nil)
  · apply Body.memcpy (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized tagged) rfl) (.copyUnique κ tagged live)
    · exact .cons (.perm (List.perm_middle (l₁ := [unique κ, donor, blocked κ]) (l₂ := [])))
        (.cons (.perm (.refl _)) .nil)
    · unfold cleanup
      apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.refl _))
      apply Body.releaseUnique (κ := κ) (ty := tagged) (.perm (.refl _))
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock]
      apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem access_client_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := variants) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := variants) (tag := 1) (by decide) rfl (.refl _)
  apply Body.new (n := 1) (by decide)
  apply Body.newLifetime []
  exact access_derived root

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.AccessClient
