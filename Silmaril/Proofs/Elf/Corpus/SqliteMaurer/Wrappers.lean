module

public import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Instructions

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Elf.Corpus.SqliteMutex
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core Env)
open Silmaril.X86 (State Word)
open Silmaril.X86.Ext

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private def WrapperDisp : Wrapper → BitVec 32
  | .enter => 0x0ff6e5
  | .leave => 0x0ff6d5

theorem prefix_test {X : Env Unit} {c : Core} {m : Memory} (w : Wrapper)
    (ready : PlainAt X (w.pc 0)) (code : w.code.LoadedIn m) (pc : c.core.rip = w.pc 0) :
    PlainStep X c m (tested c (w.pc 3)) m := by
  apply listed (r := w.code) (off := 0) (len := 3)
    (i := canonical (.test .q (.reg .rdi) .rdi))
  · exact pc.symm ▸ ready
  · exact code
  · rw [pc]; cases w <;> rfl
  · rw [pc]; cases w <;> rfl
  · cases w <;> decide
  · decide
  · cases w <;> decide +kernel
  · cases w <;> decide +kernel
  · apply test_exec
    rw [pc]
    cases w <;> rfl

theorem prefix_branch {X : Env Unit} {c : Core} {m : Memory} (w : Wrapper)
    (ready : PlainAt X (w.pc 3)) (code : w.code.LoadedIn m) :
    PlainStep X (tested c (w.pc 3)) m
      (tested c (if c.core.read .rdi = 0 then w.pc 16 else w.pc 5)) m := by
  apply listed (r := w.code) (off := 3) (len := 2) (i := canonical (.jcc8 .e 0x0b))
  · exact ready
  · exact code
  · cases w <;> rfl
  · cases w <;> rfl
  · cases w <;> decide
  · decide
  · cases w <;> decide +kernel
  · cases w <;> decide +kernel
  · apply branch_exec <;> cases w <;> rfl

theorem wrapper_null {X : Env Unit} {c : Core} {m : Memory} {ra : Word} (w : Wrapper)
    (ready : ∀ pc ∈ w.returnPCs, PlainAt X pc) (code : w.code.LoadedIn m)
    (pc : c.core.rip = w.pc 0) (null : c.core.read .rdi = 0) (stack : stackReturn c m ra) :
    ∃ fin, Retires X w.returnPCs c m fin m ∧
      fin.core.rip = ra ∧ fin.core.read .rsp = c.core.read .rsp + 8 := by
  have htest := prefix_test w (ready _ (by simp [Wrapper.returnPCs])) code pc
  have hbranch := prefix_branch (c := c) w (ready _ (by simp [Wrapper.returnPCs])) code
  simp only [null, ite_true] at hbranch
  let mid := tested c (w.pc 16)
  have hret : PlainStep X mid m (returned mid ra) m := by
    apply listed (r := w.code) (off := 16) (len := 1) (i := canonical .ret)
    · exact ready (w.pc 16) (by simp [Wrapper.returnPCs])
    · exact code
    · cases w <;> rfl
    · cases w <;> rfl
    · cases w <;> decide
    · decide
    · cases w <;> decide +kernel
    · cases w <;> decide +kernel
    · exact ret_exec stack
  refine ⟨returned mid ra, ?_, rfl, ?_⟩
  · change Retires X [w.pc 0, w.pc 3, w.pc 16] c m _ m
    rw [← pc]
    exact .cons htest (.cons hbranch (.cons hret .nil))
  · simp [returned, mid, tested, State.read, State.write]

private theorem dispatch_decoded (w : Wrapper) :
    X86.Str9FsXN.decode ((w.code.bytes.drop 5).take 6) = some (indJump (WrapperDisp w), 6) := by
  cases w <;> decide +kernel

private theorem dispatch_addr (w : Wrapper) :
    w.pc 5 + 6 + 0 + (WrapperDisp w).signExtend 64 = w.slot := by
  cases w <;> decide +kernel

theorem prefix_jump {X : Env Unit} {c : Core} {m : Memory} {target : Word} (w : Wrapper)
    (ready : PlainAt X (w.pc 5)) (code : w.code.LoadedIn m) (pc : c.core.rip = w.pc 5)
    (bound : loadN m w.slot 8 = some target) :
    PlainStep X c m (atRip c target) m := by
  apply listed (r := w.code) (off := 5) (len := 6) (i := indJump (WrapperDisp w))
  · exact pc.symm ▸ ready
  · exact code
  · rw [pc]; cases w <;> rfl
  · rw [pc]; cases w <;> rfl
  · cases w <;> decide
  · decide
  · cases w <;> decide +kernel
  · exact dispatch_decoded w
  · exact indirect_exec (pc.symm ▸ dispatch_addr w) bound

theorem wrapper_dispatch {X : Env Unit} {c : Core} {m : Memory} {target : Word} (w : Wrapper)
    (ready : ∀ pc ∈ w.dispatchPCs, PlainAt X pc) (code : w.code.LoadedIn m)
    (pc : c.core.rip = w.pc 0) (nonnull : c.core.read .rdi ≠ 0)
    (bound : loadN m w.slot 8 = some target) :
    ∃ dest, Retires X w.dispatchPCs c m dest m ∧
      dest.core.rip = target ∧ dest.core.regs = c.core.regs ∧
      dest.core.fsBase = c.core.fsBase ∧ dest.xmm = c.xmm := by
  have htest := prefix_test w (ready _ (by simp [Wrapper.dispatchPCs])) code pc
  have hbranch := prefix_branch (c := c) w (ready _ (by simp [Wrapper.dispatchPCs])) code
  rw [ite_eq_right nonnull] at hbranch
  let mid := tested c (w.pc 5)
  have hjmp := prefix_jump (c := mid) w (ready (w.pc 5) (by simp [Wrapper.dispatchPCs]))
    code rfl bound
  refine ⟨atRip mid target, ?_, rfl, rfl, rfl, rfl⟩
  change Retires X [w.pc 0, w.pc 3, w.pc 5] c m _ m
  rw [← pc]
  exact .cons htest (.cons hbranch (.cons hjmp .nil))

private def callbackCode : Silmaril.X86.Decompile.Region :=
  ⟨Unlock.callbackAddress.toNat, Unlock.callbackBytes⟩

private def pltCode : Silmaril.X86.Decompile.Region :=
  ⟨Unlock.pltAddress.toNat, Unlock.pltBytes⟩

private theorem plt_decoded :
    X86.Str9FsXN.decode (pltCode.bytes.take 6) = some (indJump 0x0ffd02, 6) := by
  decide +kernel

private theorem plt_addr :
    Unlock.pltAddress + 6 + 0 + (0x0ffd02#32).signExtend 64 =
      BitVec.ofNat 64 Unlock.jumpSlot.off := by decide +kernel

theorem callback_step {X : Env Unit} {c : Core} {m : Memory}
    (ready : PlainAt X Unlock.callbackAddress)
    (code : m.fetchBytes Unlock.callbackAddress.toNat Unlock.callbackBytes.length =
      some Unlock.callbackBytes) (pc : c.core.rip = Unlock.callbackAddress) :
    PlainStep X c m (atRip c Unlock.pltAddress) m := by
  apply listed (r := callbackCode) (off := 0) (len := 5) (i := canonical (.jmp 0xffffa05b))
  · exact pc.symm ▸ ready
  · exact callbackCode.loadedIn_of_fetchBytes (by decide) code
  · rw [pc]; rfl
  · rw [pc]; rfl
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · change Result.ok { c.core with rip := c.core.rip + 5 + (0xffffa05b#32).signExtend 64 } m = _
    rw [pc]
    rfl

theorem plt_step {X : Env Unit} {c : Core} {m : Memory} {target : Word}
    (ready : PlainAt X Unlock.pltAddress)
    (code : m.fetchBytes Unlock.pltAddress.toNat Unlock.pltBytes.length = some Unlock.pltBytes)
    (pc : c.core.rip = Unlock.pltAddress)
    (bound : loadN m (BitVec.ofNat 64 Unlock.jumpSlot.off) 8 = some target) :
    PlainStep X c m (atRip c target) m := by
  apply listed (r := pltCode) (off := 0) (len := 6) (i := indJump 0x0ffd02)
  · exact pc.symm ▸ ready
  · exact pltCode.loadedIn_of_fetchBytes (by decide) code
  · rw [pc]; rfl
  · rw [pc]; rfl
  · decide
  · decide
  · decide +kernel
  · exact plt_decoded
  · exact indirect_exec (pc.symm ▸ plt_addr) bound

theorem unlock_tail {X : Env Unit} {c : Core} {m : Memory} {target : Word}
    (readyCallback : PlainAt X Unlock.callbackAddress) (readyPlt : PlainAt X Unlock.pltAddress)
    (code : Silmaril.Elf.Corpus.SqliteMaurer.Loaded m) (pc : c.core.rip = Unlock.callbackAddress)
    (bound : loadN m (BitVec.ofNat 64 Unlock.jumpSlot.off) 8 = some target) :
    Retires X [Unlock.callbackAddress, Unlock.pltAddress] c m (atRip c target) m := by
  have hcb := callback_step readyCallback code.callback pc
  have hplt := plt_step (c := atRip c Unlock.pltAddress) readyPlt code.plt rfl bound
  rw [← pc]
  exact .cons hcb (.cons hplt .nil)

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer
