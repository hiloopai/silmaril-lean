module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionClient

theorem instruction_client_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 3) (by decide)
  apply Body.intLiteral 37 (by decide)
  apply Body.letInstr (.path (.var (x := "literal") (by decide)) (slot := .value .integer) rfl)
    (by decide) (.cons (.perm (.refl _)) .nil)
  apply Body.seqInstr
    (.sumAssign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (variants := variants) (tag := 0) rfl
      (.whole (.uninit 3) (.initialized choiceLayout) rfl))
  · exact .cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil)
  · apply Body.caseOwn (p := .var "choice") (owner := .whole (.initialized choiceLayout))
      (variants := variants) arms (.var (by decide)) rfl (.perm (.refl _)) rfl
    intro i payload branch mode lookup arm
    cases i with
    | zero =>
      obtain rfl : payload = .integer := (Option.some.inj lookup).symm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
      simp only [caseContext, readPayload]
      apply Body.deref (.layout .integer rfl) (by decide) (.offset (.var (by decide)))
        (.copySlice 3 .integer) (.perm (.swap _ _ _))
      apply Body.releaseValue (p := .var "loaded") (ty := .integer) (.perm (.refl _))
      apply Body.deleteParts (variants := variants) (payload := .integer)
        (.var (by decide)) (by simp [variants]) (.swap _ _ _)
      unfold finish
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    | succ i =>
      cases i with
      | zero =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
        simp only [caseContext, deleteWhole, finish]
        apply Body.delete (ty := .initialized choiceLayout) (by decide) (.perm (.refl _))
        apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
        apply Body.new (n := 0) (by decide)
        exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
      | succ i => simp [arms] at arm

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionClient
