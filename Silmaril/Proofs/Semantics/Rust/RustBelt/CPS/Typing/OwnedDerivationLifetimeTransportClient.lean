module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.LifetimeTransportClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.LifetimeTransportClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation Lifetime
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.LifetimeTransportClient

theorem lifetime_transport_client_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.intLiteral 37 (by decide)
  apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) (.initialized .integer) rfl)
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  apply Body.newLifetime []
  intro parent
  apply Body.newLifetimeWithAtom [parent]
  intro atom
  let aliasLft := lifetimeWithParents [parent] atom
  let L : LocalCtx := [(parent, []), (root, [])]
  let E := equalizedExternal [] aliasLft parent
  have forward : LifetimeInclusion L E aliasLft parent := .externalEdge List.mem_cons_self
  have reverse : LifetimeInclusion L E parent aliasLft :=
    .externalEdge (List.mem_cons_of_mem _ List.mem_cons_self)
  apply Body.equalizeLifetime
  apply Body.borrowBox (p := .var "box") (κ := aliasLft) (ty := .integer)
    (.var (by decide)) (.perm (.refl _))
  apply Body.letCont (entryL := L) #v["view", "owner", "spare"] (transferSlots parent)
    (by decide) (by decide) (by simp)
  · have live : CallLifetime L parent E := .fromParents List.mem_cons_self (by simp)
    simp [argumentContext, transferSlots]
    unfold receive
    apply Body.deref (.layout .integer rfl) (by decide) (.var (by decide))
      (.copyUnique parent .integer live) (.perm (.refl _))
    apply Body.releaseValue (p := .var "loaded") (ty := .integer) (.perm (.refl _))
    apply Body.releaseUnique (p := .var "view") (κ := parent) (ty := .integer) (.perm (.refl _))
    apply Body.endLifetime
    simp [unblockContext, Slot.unblock]
    apply Body.delete (ty := .initialized .integer) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.contConsequence (offered := [LocalTarget.framed "accept" L (transferSlots aliasLft)])
    · intro target member
      rcases List.mem_singleton.mp member with rfl
      exact ⟨transferSlots parent, List.mem_cons_self,
        .cons (.unique .integer reverse) (.cons (.blockedBox .integer forward) (.cons (.refl _) .nil))⟩
    · apply Body.jumpLocal #v["box", "box", "frame"] (by simp) (by decide)
        List.mem_cons_self (.refl _)
      simp [argumentContext, transferSlots]
      exact .cons (.perm (.refl _)) (.blocked (.refl _) (.cons (.perm (.refl _)) .nil))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.LifetimeTransportClient
