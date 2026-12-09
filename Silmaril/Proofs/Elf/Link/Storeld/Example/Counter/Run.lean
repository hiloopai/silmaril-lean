module

public import Silmaril.Elf.Link.Storeld.Example.Counter.Defs
public import Silmaril.Elf.Link.Storeld.Loader.Thms

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Example.Counter

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.DynElf.Elf (Phdr)
open Silmaril.Elf.Link.DynElf (nm)
open Silmaril.Elf.Link.Dyn.Proc (PState)
open Silmaril.Process (Memory)
open Silmaril.X86

theorem wf : checkStoreldWf counterFile = true := by decide +kernel

private def rx : Phdr := ⟨1, 5, 0, 0, 0x419, 0x419⟩

private theorem rx_mem : rx ∈ counterImage.loads := by decide +kernel

theorem relr_targets : counterImage.relrTargets = [0x2008, 0x2010] := by decide +kernel

private theorem stub_valid : counterStub.Valid counterImage counterFile :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨rx, rx_mem, rfl, by decide +kernel, by decide +kernel⟩⟩

private theorem add_code : counterImage.CodeAt counterFile codeOffset (Ext.encode counterInstruction) :=
  ⟨rx, rx_mem, rfl, by decide +kernel, by decide +kernel⟩

private theorem counter_permissions {mem : Memory}
    (resident : counterImage.Resident counterFile counterBase mem) :
    mem.Permitted .read counterAddr.toNat 8 ∧ mem.Permitted .write counterAddr.toNat 8 := by
  have access (k : Nat) (hk : k < 8) :
      mem.permits .read (counterAddr.toNat + k) = true ∧
      mem.permits .write (counterAddr.toNat + k) = true := by
    obtain ⟨p, hp, v, hlo, hhi, eq, writable⟩ := counter_owns hk
    rw [eq]
    obtain ⟨r, w, _⟩ := resident.permissions p hp v hlo hhi
    exact ⟨r, w.trans writable⟩
  rw [Memory.Permitted, Memory.Permitted, Memory.checkSpan_iff, Memory.checkSpan_iff]
  exact ⟨⟨by decide, by decide, fun k hk => (access k hk).1⟩,
    ⟨by decide, by decide, fun k hk => (access k hk).2⟩⟩

theorem verified : counterComponent.Verified counterFile noScratch := by
  intro off entry s pc res inv pre
  have ex : counterImage.exports = [⟨0x200, 266, nm "increment"⟩] := by decide +kernel
  have offset : off = codeOffset := by
    rcases entry with ⟨e, he, rfl⟩ | ⟨h, _⟩
    · rw [ex, List.mem_singleton] at he
      subst e
      rfl
    · exact (h rfl).elim
  subst off
  obtain ⟨n, old⟩ := inv
  obtain ⟨readable, writable⟩ := counter_permissions res
  let after : Memory := { s.m.memory with
    bytes := Memory.install s.m.memory.bytes counterAddr.toNat (Ext.leBytes (n + 1) 8) }
  have store : Ext.storeN s.m.memory counterAddr 8 (n + 1) = some after := by
    unfold Ext.storeN Memory.writeBytes
    rw [Ext.length_leBytes, show s.m.memory.checkSpan .write counterAddr.toNat 8 = true from writable]
    rfl
  have only := Ext.storeN_writesOnly store
  have frame := (Memory.writesOnly_iff_writesWithin ..).mp only
  have readableAfter : after.Permitted .read counterAddr.toNat 8 :=
    (frame.permitted_iff .read _ _).mpr readable
  let mid : PState := { s with m := ⟨{ s.m.core with
    rip := 0x500408
    flags := Ext.addFlagsN n 1 }, after⟩ }
  have new : counterValue mid = some (n + 1) := Ext.loadN_storeN_eight store readableAfter
  have add : Open9.step s.m = some mid.m := by
    refine Open9.step_of_listed (o := 0) (l := 8) (i := .ext8 (.base counterInstruction))
      (add_code.loaded res (by decide)) (by simpa using pc) (by decide) (by decide) ?_
    change Ext.exec counterInstruction s.m.core s.m.memory 8 = .ok mid.m.core mid.m.memory
    have addr : s.m.core.rip + 0x1c00#64 = counterAddr := by
      rw [pc]
      rfl
    change Ext.loadN s.m.memory counterAddr 8 = some n at old
    simp [counterInstruction, Ext.exec, Ext.aluStep, Ext.readRM, Ext.writeRM, Ext.Sz.bytes, Ext.retire]
    rw [addr, old]
    simp [Ext.AluOp.resultN, Ext.AluOp.flagsN]
    have stored : Ext.storeN s.m.memory counterAddr 8 (n + 1#64) = some after := store
    rw [stored]
    simp [mid, pc, codeOffset, counterBase]
  have callPre : leafContract.Requires mid := by
    obtain ⟨sp, ret⟩ := pre
    refine ⟨sp, ?_⟩
    change after.readBytes initialSP.toNat 8 = _
    have same := frame.readBytes (address := initialSP.toNat) (length := 8) (by
      intro k hk inside
      change 0x502000 ≤ 0x900008 + k ∧ 0x900008 + k < 0x502000 + 8 at inside
      omega)
    exact same.trans ret
  have writes : Memory.WritesWithin s.m.memory mid.m.memory
      (fun a => noScratch a ∨ counterImage.owns counterBase a) := by
    apply frame.mono
    intro a ha
    have hk : a - counterAddr.toNat < 8 := by omega
    rw [← Nat.add_sub_of_le ha.1]
    exact Or.inr (counter_owns hk)
  refine .step codeOffset ⟨rx, rx_mem, rfl, by decide⟩ pc add rfl rfl writes ⟨_, new⟩ ?_
  exact .invoke counterStub stub_valid rfl callPre (fun t post _ _ keep _ _ =>
    .done ⟨post, ⟨n, old, counter_keeps_value keep new⟩⟩)

end Silmaril.Proofs.Elf.Link.Storeld.Example.Counter
