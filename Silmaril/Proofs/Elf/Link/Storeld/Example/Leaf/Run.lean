module

public import Silmaril.Elf.Link.Storeld.Example.Leaf.Defs
public import Silmaril.Elf.Link.Storeld.Loader.Thms

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Example.Leaf

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.DynElf.Elf (Phdr)
open Silmaril.Elf.Link.DynElf (nm)
open Silmaril.Elf.Link.Dyn.Proc (PState)
open Silmaril.Process (Memory)
open Silmaril.X86

theorem wf : checkStoreldWf leafFile = true := by decide +kernel

private def rx : Phdr := ⟨1, 5, 0, 0, 0x406, 0x406⟩

private theorem mov_code : leafImage.CodeAt leafFile codeOffset [0xb8, 7, 0, 0, 0] :=
  ⟨rx, by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

private theorem ret_code : leafImage.CodeAt leafFile 0x405 [0xc3] :=
  ⟨rx, by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem verified : leafComponent.Verified leafFile noScratch := by
  intro off entry s pc resident _ pre
  have ex : leafImage.exports = [⟨0x200, 142, nm "result"⟩] := by decide +kernel
  have offset : off = codeOffset := by
    rcases entry with ⟨e, he, rfl⟩ | ⟨h, _⟩
    · rw [ex, List.mem_singleton] at he
      subst e
      rfl
    · exact (h rfl).elim
  subst off
  have ready : stackReady s := by
    obtain ⟨sp, ret⟩ := pre
    exact ⟨by simpa [callInput] using sp, ret⟩
  let mid : PState := { s with m := ⟨{ s.m.core.write .rax 7 with rip := 0x400405 }, s.m.memory⟩ }
  have mov : Open9.step s.m = some mid.m := by
    refine Open9.step_of_listed (o := 0) (l := 5) (i := .ext8 (.base (.movI32 .rax 7)))
      (mov_code.loaded resident (by decide)) (by simpa using pc) (by decide) (by decide) ?_
    change Ext.exec (.movI32 .rax 7) s.m.core s.m.memory 5 = .ok mid.m.core mid.m.memory
    simp [Ext.exec, Ext.Sz.write, Ext.retire, mid, pc, leafBase, codeOffset]
  have msp : mid.m.core.read .rsp = initialSP := by simpa [mid] using ready.1
  have pop : popWord mid.m.core mid.m.memory =
      some (returnPC, mid.m.core.write .rsp (initialSP + 8#64)) := by
    refine (popWord_of_readBytes (value := returnPC) ?_).trans ?_
    · rw [msp, ← Ext.leBytes_eight]
      exact ready.2
    · rw [msp]
  let last : PState :=
    { mid with m := ⟨{ mid.m.core.write .rsp (initialSP + 8#64) with rip := returnPC }, mid.m.memory⟩ }
  have ret : Open9.step mid.m = some last.m := by
    refine Open9.step_of_listed (o := 0) (l := 1) (i := .ext8 (.base .ret))
      (ret_code.loaded resident (by decide)) rfl (by decide) (by decide) ?_
    change Ext.exec .ret mid.m.core mid.m.memory 1 = .ok last.m.core last.m.memory
    simp [Ext.exec, pop, last]
  have firstMapped : leafImage.mapped 5 codeOffset 1 :=
    ⟨rx, by decide +kernel, rfl, by decide⟩
  have nextMapped : leafImage.mapped 5 0x405 1 :=
    ⟨rx, by decide +kernel, rfl, by decide⟩
  exact .step codeOffset firstMapped pc mov rfl rfl (.refl _ _) trivial
    (.step 0x405 nextMapped rfl ret rfl rfl (.refl _ _) trivial
      (.done ⟨rfl, by simp [last], by simp [last, mid]⟩))

end Silmaril.Proofs.Elf.Link.Storeld.Example.Leaf
