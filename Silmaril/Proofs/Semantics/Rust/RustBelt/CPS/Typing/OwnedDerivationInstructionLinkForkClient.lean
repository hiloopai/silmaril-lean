module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.ForkClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.InstructionLink.Client.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkForkClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation Lifetime
open OwnedDerivation.InstructionLinkForkClient
open OwnedDerivation.InstructionLinkClient (box result full vacant integer frame readDecl storeDecl
  read_certificate store_certificate)
open Iris

private theorem worker_source (κ : Lft) :
    InstructionClient (imports κ) "childReturn" [] ["childReturn", "p"] [(box, full)]
      worker [] [] (.owned .integer) := by
  unfold worker
  apply InstructionClient.letInstr
    (.imported (readDecl []) (.fixed List.mem_cons_self) (by simp [readDecl, List.subset_def]) rfl
      (by simp [readDecl]))
    (by decide) (.cons (.perm (.refl _)) .nil)
  change InstructionClient (imports κ) "childReturn" [] ["result", "childReturn", "p"]
    [(box, vacant), (result, integer)] _ [] [] (.owned .integer)
  apply InstructionClient.seqInstr
    (.imported (storeDecl []) (.fixed (List.mem_cons_of_mem _ List.mem_cons_self))
      (by simp [storeDecl, List.subset_def]) rfl (by simp [storeDecl]))
    (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
  exact .body (Body.returnBox (by decide) (by decide) (.perm (.refl _)))

theorem source : InstructionMainDerivation imports "ret" code := by
  intro κ
  unfold code
  apply InstructionClient.letInstr (.source (.primitive (.new 2))) (by decide) .nil
  apply InstructionClient.letInstr (.source (.primitive (.new 1))) (by decide) .nil
  apply InstructionClient.letInstr (.source (.primitive (.intLiteral 17))) (by decide) .nil
  apply InstructionClient.seqInstr
    (.sourceSeq (.primitive (.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized .integer) rfl))))
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  have inputs : argumentContext #v["p"] #v[full] = [(InstructionLinkClient.box, full)] := by
    simp [argumentContext, InstructionLinkClient.box]
  apply InstructionClient.forkSend (rest := [frame]) #v["p"] #v[full] .integer (by decide) (by simp)
  · rw [inputs]
    intro entry mem
    rcases List.mem_singleton.mp mem with rfl
    exact .box .integer
  · rw [inputs]
    exact .cons (.perm (.refl _)) .nil
  · rw [inputs]
    exact worker_source κ
  · apply InstructionClient.body
    unfold parent
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem certificates {GF : BundledGFunctors} [TypeG GF] (κ : Lft) :
    InstructionCertificates (GF := GF) (imports κ) := by
  intro decl member
  cases member with
  | fixed mem =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact read_certificate []
    · cases List.mem_singleton.mp mem
      exact store_certificate []
  | instantiate _ mem _ _ => cases mem
  | atLifetime _ mem _ => cases mem

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.InstructionLinkForkClient
