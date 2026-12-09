module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ContinuationClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt.CPS.Typing
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

theorem local_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] localJumpBody := by
  unfold localJumpBody
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (by decide) rfl (.refl _)
  apply Body.letCont (entryL := L) #v["arg"] #v[.whole (.initialized (.sum [.unit]))]
    (by decide) (by decide) (by simp)
  · simp [argumentContext]
    apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.delete (by decide) (.perm (List.Perm.swap _ _ _))
    apply Body.letpath (by decide) (.var (by decide)) (.perm (.refl _))
    apply Body.jumpLocal #v["passed"] (by simp) (by decide) List.mem_cons_self (.refl _)
    simp [argumentContext]
    exact .cons (.perm (.refl _)) .nil

theorem two_argument_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] twoArgumentJumpBody := by
  unfold twoArgumentJumpBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.letCont (entryL := L) #v["smallArg", "wideArg"] #v[.whole (.initialized (.sum [.unit])), .whole (.uninit 2)]
    (by decide) (by decide) (by simp)
  · simp [argumentContext]
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (List.Perm.swap _ _ _))
    apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.jumpLocal #v["source", "wide"] (by simp) (by decide) List.mem_cons_self (.refl _)
    simp [argumentContext]
    exact .cons (.perm (List.Perm.swap _ _ _)) (.cons (.perm (.refl _)) .nil)

theorem zero_argument_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] zeroArgumentJumpBody := by
  unfold zeroArgumentJumpBody
  apply Body.letCont (entryL := L) #v[] #v[] (by decide) (by decide) (by simp)
  · simp [argumentContext]
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.jumpLocal #v[] (by simp) (by decide) List.mem_cons_self (.refl _)
    simpa [argumentContext] using ExtractInputs.nil

theorem lexical_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] lexicalJumpBody := by
  let slots : Vector Slot 2 := #v[.whole (.initialized (.sum [.unit])), .whole (.uninit 2)]
  unfold lexicalJumpBody
  apply Body.letCont (entryL := L) #v["smallArg", "wideArg"] slots (by decide) (by decide) (by simp)
  · simp [argumentContext, slots]
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (List.Perm.swap _ _ _))
    apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.letCont (entryL := L) #v["first", "second"] slots (by decide) (by decide) (by simp)
    · apply Body.jumpLocal #v["first", "second"] (by simp) (by decide) List.mem_cons_self (.refl _)
      simp [argumentContext, slots]
      exact .cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil)
    · apply Body.new (n := 1) (by decide)
      apply Body.sumUnit (variants := [.unit]) (by decide) rfl (.refl _)
      apply Body.new (n := 2) (by decide)
      apply Body.contContext (required := [LocalTarget.framed "relay" L (slots)])
      · intro target member
        rcases List.mem_singleton.mp member with rfl
        exact List.mem_cons_self
      · apply Body.jumpLocal #v["small", "wide"] (by simp) (by decide) List.mem_cons_self (.refl _)
        simp [argumentContext, slots]
        exact .cons (.perm (List.Perm.swap _ _ _)) (.cons (.perm (.refl _)) .nil)

theorem recursive_jump_derived {L : LocalCtx} : Body "return" L ["return"] [] recursiveJumpBody := by
  let variants : List Layout := [.unit, .unit]
  let flag : Contents := .initialized (.sum variants)
  let slots : Vector Slot 2 := #v[.whole (.uninit 2), .whole flag]
  unfold recursiveJumpBody
  apply Body.letContRec (entryL := L) #v["data", "flag"] slots (by decide) (by decide) (by simp)
  · simp [argumentContext, slots]
    apply Body.caseOwn (p := .var "flag") (owner := .whole flag) (variants := variants)
      [(recursiveJumpRetry, .whole), (recursiveJumpExit, .whole)]
      (.var (by decide)) rfl (.perm (.swap _ _ _)) rfl
    intro i payload branch mode lookup arm
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
      simp only [caseContext, recursiveJumpRetry]
      apply Body.delete (ty := flag) (by decide) (.perm (.refl _))
      apply Body.new (n := 1) (by decide)
      apply Body.sumUnit (variants := variants) (tag := 1) (by decide) rfl (.refl _)
      apply Body.jumpLocal #v["data", "ready"] (by simp) (by decide) List.mem_cons_self (.refl _)
      simp [argumentContext]
      exact .cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil)
    | succ i =>
      cases i with
      | zero =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
        simp only [caseContext, recursiveJumpExit]
        apply Body.delete (ty := flag) (by decide) (.perm (.refl _))
        apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
        apply Body.new (n := 0) (by decide)
        exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
      | succ i => simp [variants] at lookup
  · apply Body.new (n := 2) (by decide)
    apply Body.new (n := 1) (by decide)
    apply Body.sumUnit (variants := variants) (tag := 0) (by decide) rfl (.refl _)
    apply Body.jumpLocal #v["saved", "start"] (by simp) (by decide) List.mem_cons_self (.refl _)
    simp [argumentContext, slots]
    exact .cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil)

theorem lifetime_relay_derived : MainDerivation "return" lifetimeRelayBody := by
  intro parent
  unfold lifetimeRelayBody
  apply Body.newLifetime [parent]
  intro child
  let current : LocalCtx := [(child, [parent]), (parent, [])]
  let entryL : LocalCtx := [(parent, []), (child, [parent])]
  let slots : Vector Slot 1 := #v[.whole (.uninit 2)]
  have reorder : LocalLifetimeIncl current entryL := .swap _ _ []
  apply Body.letContRec (entryL := entryL) #v["arg"] slots (by decide) (by decide) (by simp)
  · apply Body.lifetimeContext reorder.symm
    apply Body.endLifetime
    simp [argumentContext, slots]
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.letCont (entryL := current) #v["forward"] slots (by decide) (by decide) (by simp)
    · apply Body.jumpLocal #v["forward"] (by simp) (by decide) List.mem_cons_self reorder
      simp [argumentContext, slots]
      exact .cons (.perm (.refl _)) .nil
    · apply Body.new (n := 2) (by decide)
      apply Body.jumpLocal #v["box"] (by simp) (by decide) List.mem_cons_self (.refl _)
      simp [argumentContext, slots]
      exact .cons (.perm (.refl _)) .nil

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
