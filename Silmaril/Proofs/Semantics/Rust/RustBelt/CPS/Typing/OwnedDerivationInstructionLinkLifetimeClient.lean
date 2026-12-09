module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.LifetimeClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkLifetimeClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation Lifetime
open OwnedDerivation.InstructionLinkLifetimeClient
open Iris Iris.BI

theorem source : InstructionMainDerivation imports "ret" code := by
  intro outer
  unfold code
  apply InstructionClient.letInstr (.source (.primitive (.new 2))) (by decide) .nil
  apply InstructionClient.letInstr (.source (.primitive (.new 1))) (by decide) .nil
  apply InstructionClient.letInstr (.source (.primitive (.intLiteral 17))) (by decide) .nil
  apply InstructionClient.seqInstr
    (.sourceSeq (.primitive (.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized .integer) rfl))))
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  apply InstructionClient.letInstr (.source (.primitive (.intLiteral 41))) (by decide) .nil
  apply InstructionClient.newLifetime []
  intro κ
  let L : LocalCtx := [(κ, []), (outer, [])]
  let original : Expr × Slot := (owner, .whole (.initialized .integer))
  have borrow : ContextIncl L [] [seed, original, frame] [view κ, blocked κ, seed, frame] :=
    .trans (.perm (.swap _ _ _)) (.frame [seed, frame] (.borrow owner κ .integer))
  apply InstructionClient.consequence (offered := []) (.refl _) (by simp [LocalTargets.Consequence]) borrow
  have take : ExtractInputs [view κ, blocked κ, seed, frame] [view κ, seed] [blocked κ, frame] :=
    .cons (.perm (.refl _)) (.cons (.perm (.swap _ _ _)) .nil)
  apply InstructionClient.seqInstr
    (.imported (storeDecl outer κ) (.atLifetime (storeDecl outer) List.mem_cons_self κ)
      (by simp [storeDecl, List.subset_def]) rfl (by simp [storeDecl])) take
  have release : ContextIncl L [] [view κ, blocked κ, frame] [blocked κ, frame] :=
    .frame [blocked κ, frame] (.drop (view κ))
  apply InstructionClient.consequence (offered := []) (.refl _) (by simp [LocalTargets.Consequence]) release
  apply InstructionClient.endLifetime
  simp [unblockContext, Slot.unblock, blocked, frame]
  apply InstructionClient.body
  unfold cleanup
  apply Body.delete (ty := .initialized .integer) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

variable {GF : BundledGFunctors} [TypeG GF]
local bi (IProp GF)

private theorem store_certificate (outer κ : Lft) :
    InstructionCertificate (GF := GF) (storeDecl outer κ) := by
  intro env captures
  let L : LocalCtx := [(κ, []), (outer, [])]
  let output : InstructionOutput := ⟨[view κ], none⟩
  have live : CallLifetime L κ := .fromParents List.mem_cons_self (by simp)
  have rule : Instruction env.names L [] [view κ, seed] store output :=
    .primitive (.assign (.layout .integer rfl)
      (.var (captures (by simp [storeDecl]))) (.var (captures (by simp [storeDecl])))
      (.unique κ .integer live))
  change ⊢ typedInstruction [] L (Context.interp env [view κ, seed]) (env.close store) (output.interp env)
  exact instruction_typed (GF := GF) rule [] (by simp) env (.refl _)

theorem certificates (outer : Lft) : InstructionCertificates (GF := GF) (imports outer) := by
  intro decl member
  cases member with
  | fixed mem => cases mem
  | instantiate _ mem _ _ => cases mem
  | atLifetime family mem κ =>
    rcases List.mem_singleton.mp mem with rfl
    exact store_certificate outer κ

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkLifetimeClient
