module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ComputedContinuationClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ComputedContinuationClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation Lifetime
open CPS.Typing.OwnedDerivation.ComputedContinuationClient

private def target (L : LocalCtx) : LocalTarget := LocalTarget.selectBool "loop" L (1 : Fin 2) demand

private theorem compare_derived {imports scope L name}
    (nameBound : name ∈ scope) (targetBound : "loop" ∈ scope)
    (leftFresh : "left" ∉ scope) (rightFresh : "right" ∉ "left" :: scope)
    (flagFresh : "flag" ∉ "right" :: "left" :: scope) (left right : Int) :
    InstructionClient imports "ret" L scope [box name] (compareJump name left right) [target L] L := by
  unfold compareJump
  apply InstructionClient.letInstr (.source (.primitive (.intLiteral left))) leftFresh .nil
  apply InstructionClient.letInstr (.source (.primitive (.intLiteral right))) rightFresh .nil
  refine InstructionClient.letJumpSelect (entryL := L) (position := (1 : Fin 2)) (branches := demand)
    (args name) (.source (.primitive (.intOp .le (.var (by simp)) (.var (by simp))))) flagFresh
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil)) ?_
  refine ⟨by simp [InstructionOutput.toTemplate, capturedOutput, intOpLayout], rfl, ?_, ?_,
    List.mem_cons_self, .refl _, ?_⟩
  · intro i
    by_cases zero : i.val = 0
    · have eq : i = (0 : Fin 2) := Fin.ext zero
      subst i
      exact .var (by simp [nameBound])
    · have eq : i = (1 : Fin 2) := Fin.ext (by have inside := i.isLt; omega)
      subst i
      exact .var List.mem_cons_self
  · simp [targetBound]
  · intro b
    let flag : Expr × Slot := (.var "flag", .value .boolean)
    have dropFlag : ContextIncl L [] [flag, box name] [box name] :=
      .frame [box name] (.drop flag)
    cases b
    · exact dropFlag
    · exact dropFlag.trans (.product (ProductContext.split (p := .var name) (owner := packed)
        (fields := fields) (frame := []) rfl (.refl _)))

theorem derived : InstructionMainDerivation (fun _ => {}) "ret" code := by
  intro root
  let L : LocalCtx := [(root, [])]
  unfold code
  apply InstructionClient.letContRecSelect (entryL := L) #v["data", "tag"] 1 demand arms
    (by decide) (by decide) (by simp)
  · simp [TargetContract.captures, demand, ContextTemplate.captures, TemplatePath.captured]
  · intro b
    cases b
    · simp [demand, ContextTemplate.plug, TemplatePath.instantiate]
      exact compare_derived (L := L) (scope := ["loop", "data", "tag", "ret"]) (name := "data")
        (by decide) (by decide) (by decide) (by decide) (by decide) 0 1
    · apply InstructionClient.body
      simp [demand, ContextTemplate.plug, TemplatePath.instantiate]
      change Body "ret" L ["loop", "data", "tag", "ret"]
        (productParts (.var "data") 1 fields 0) finish [target L] L
      unfold finish
      apply Body.productContext (ProductContext.merge (p := .var "data") (owner := packed)
        (fields := fields) (frame := []) rfl (by simp [fields])
        (by simp [packed, Slot.allocation, Contents.width, Layout.width, fields, totalWidth]))
      apply Body.delete (ty := .initialized (.product fields)) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · unfold start
    apply InstructionClient.letInstr (.source (.primitive (.new 1))) (by decide) .nil
    apply InstructionClient.letInstr (.source (.primitive (.intLiteral 17))) (by decide) .nil
    apply InstructionClient.seqInstr
      (.sourceSeq (.primitive (.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
        (.whole (.uninit 1) (.initialized .integer) rfl))))
      (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
    apply InstructionClient.consequence (offered := [target L]) (.refl _)
      (by simp [target, LocalTarget.selectBool, LocalTargets.Consequence])
      (.product (ProductContext.packUnit (p := .var "p") (ty := .integer) (frame := []) (.refl _)))
    exact compare_derived (scope := ["initial", "p", "loop", "ret"]) (name := "p")
      (by decide) (by decide) (by decide) (by decide) (by decide) 1 0

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ComputedContinuationClient
