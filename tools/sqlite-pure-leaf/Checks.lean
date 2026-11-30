module

import Silmaril.X86.PureLeaf.Thms
import Silmaril.X86.PureLeaf.CFG.Thms

open Silmaril.X86 (Byte Word MState)
open Silmaril.X86.PureLeaf

private def object (code : List Byte) : FunctionObject := ⟨⟨0x1000, code⟩, 0, .sysv64, []⟩
private def one : Program := ⟨.constant 1, []⟩
private def zero : Program := ⟨.zeroWithFlags, []⟩
private def getter := object [0xb8, 1, 0, 0, 0, 0xc3]

example : Correct getter one := check_sound (by decide +kernel)
example : check getter ⟨.constant 2, []⟩ = false := by decide +kernel
example : check (object [0xb8, 2, 0, 0, 0, 0xc3]) one = false := by decide +kernel

-- Both XOR register directions and an entry offset that skips unrelated bytes.
example : Correct (object [0x31, 0xc0, 0xc3]) zero := check_sound (by decide +kernel)
example : Correct { (object [0x0f, 0x33, 0xc0, 0xc3]) with entryOffset := 1 } zero :=
  check_sound (by decide +kernel)

-- A store, a load, a branch, a call, and an instruction outside this fragment.
example : check (object [0xb8, 1, 0, 0, 0, 0x89, 0x07, 0xc3]) one = false := by decide +kernel
example : check (object [0x8b, 0x07, 0xc3]) one = false := by decide +kernel
example : check (object [0xb8, 1, 0, 0, 0, 0xeb, 0, 0xc3]) one = false := by decide +kernel
example : check (object [0xe8, 0, 0, 0, 0, 0xc3]) one = false := by decide +kernel
example : check (object [0xb8, 1, 0, 0, 0, 0x90, 0xc3]) one = false := by decide +kernel
example : check (object [0xb8, 1, 0, 0, 0, 0x0f, 0xc3]) one = false := by decide +kernel

-- No bytes after RET, no truncation, no access to uninitialized EAX or stack adjustment.
example : check (object [0xb8, 1, 0, 0, 0, 0xc3, 0xc3]) one = false := by decide +kernel
example : check (object [0xb8, 1, 0, 0, 0]) one = false := by decide +kernel
example : check (object [0x83, 0xe0, 0xf8, 0xb8, 1, 0, 0, 0, 0xc3]) one = false := by
  decide +kernel
example : check (object [0xbc, 1, 0, 0, 0, 0xc3]) one = false := by decide +kernel

example : check { getter with abi := .ms64 } one = false := by decide +kernel
example : check { getter with entryOffset := 6 } one = false := by decide +kernel
example : check { getter with relocationOffsets := [1] } one = false := by decide +kernel

private def compareSelect := object [0x83, 0xfe, 0xff, 0x0f, 0x4d, 0xc2, 0xc3]
private def compareOps : List RegisterOp := [.cmpImm8 .rsi 255, .selectGe32 .eax .rdx]

example : RegisterCorrect compareSelect compareOps := check_registers_sound (by decide +kernel)
example : checkRegisters compareSelect [.cmpImm8 .rsi 254, .selectGe32 .eax .rdx] = false := by
  decide +kernel
example : checkRegisters compareSelect [.cmpImm8 .rsi 255, .selectGe32 .eax .rcx] = false := by
  decide +kernel

-- The matching instruction shapes also need the CMP flag dependency.
example : checkRegisters (object [0x0f, 0x4d, 0xc2, 0xc3]) [.selectGe32 .eax .rdx] = false := by
  decide +kernel
example : checkRegisters (object [0x83, 0xfe, 0xff, 0x31, 0xc9, 0x0f, 0x4d, 0xc2, 0xc3])
    [.cmpImm8 .rsi 255, .zero32 .ecx, .selectGe32 .eax .rdx] = false := by
  decide +kernel

-- Wrong condition, 64-bit width, memory source, and a callee-saved destination.
example : checkRegisters (object [0x83, 0xfe, 0xff, 0x0f, 0x4f, 0xc2, 0xc3]) compareOps = false := by
  decide +kernel
example : checkRegisters (object [0x83, 0xfe, 0xff, 0x48, 0x0f, 0x4d, 0xc2, 0xc3])
    compareOps = false := by decide +kernel
example : checkRegisters (object [0x83, 0xfe, 0xff, 0x0f, 0x4d, 0x02, 0xc3]) compareOps = false := by
  decide +kernel
example : checkRegisters (object [0xbb, 1, 0, 0, 0, 0xc3]) [.move32 .eax 1] = false := by
  decide +kernel
example : checkRegisters { compareSelect with relocationOffsets := [1] } compareOps = false := by
  decide +kernel

-- A matching SETAE cannot consume arbitrary entry flags or flags from a clobbered compare.
example : checkRegisters (object [0x0f, 0x93, 0xc0, 0xc3]) [.setAeAl] = false := by
  decide +kernel
example : checkRegisters (object [0x48, 0x39, 0xf8, 0x31, 0xc9, 0x0f, 0x93, 0xc0, 0xc3])
    [.cmpReg64 .rax .rdi, .zero32 .ecx, .setAeAl] = false := by decide +kernel

-- A readable slot is a runtime obligation, even when the object checks.
example (m : MState) (exit : Word)
    (missing : m.memory.readBytes (m.core.read .rsp).toNat 8 = none) : ¬ CallReady m exit := by
  intro call
  have slot := call.returnSlot
  rw [missing] at slot
  cases slot

example (arg : BitVec 32) :
    (Program.mk (.addArg 7) [.andMask 0xf8]).result arg = (arg + 7) &&& 0xfffffff8 := by
  simp [Program.result, Program.eval, evalOps, Op.eval, Init.eval]

/-- info: 'Silmaril.X86.PureLeaf.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_sound

/-- info: 'Silmaril.X86.PureLeaf.check_registers_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_registers_sound

/-- info: 'Silmaril.X86.PureLeaf.Correct.observational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correct.observational

/-- info: 'Silmaril.X86.PureLeaf.RegisterCorrect.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RegisterCorrect.result

namespace CFGChecks

-- CMP EDI,0; JE +1; RET; RET.
private def conditional := object [0x83, 0xff, 0, 0x74, 1, 0xc3, 0xc3]
private def branchProgram (condition : Silmaril.X86.Ext.Cond) : CFG.Program := [
  ⟨0, 3, 2, .unknown, .op (.registers (.cmpImm8 .rdi 0))⟩,
  ⟨3, 2, 1, .comparison, .branch condition 6⟩,
  ⟨5, 1, 0, .unknown, .ret⟩,
  ⟨6, 1, 0, .unknown, .ret⟩]

example : CFG.Correct conditional (branchProgram .e) := CFG.check_sound (by decide +kernel)
example : CFG.check conditional (branchProgram .ne) = false := by decide +kernel

-- The entry suffix decodes as RET, but starts inside the original MOV immediate.
example : CFG.check { (object [0xb8, 0, 0, 0, 0xc3]) with entryOffset := 4 }
    [⟨0, 1, 0, .unknown, .ret⟩] = false := by decide +kernel

-- The displacement agrees with the IR, but +3 is a byte inside MOV's immediate.
private def interior := object [0xeb, 1, 0xb8, 0xc3, 0, 0, 0, 0xc3]
private def interiorJump : CFG.Node := ⟨0, 2, 2, .unknown, .jump 3⟩
example : interiorJump.checkDecode interior = true := by decide +kernel
example : CFG.check interior [interiorJump,
    ⟨2, 5, 1, .unknown, .op (.registers (.move32 .eax 195))⟩,
    ⟨7, 1, 0, .unknown, .ret⟩] = false := by decide +kernel
example : CFG.check (object [0xeb, 1, 0xc3]) [
    ⟨0, 2, 1, .unknown, .jump 3⟩, ⟨2, 1, 0, .unknown, .ret⟩] = false := by decide +kernel

-- A backward JMP to itself decodes exactly, but the edge cannot decrease.
example : CFG.check (object [0xeb, 0xfe]) [⟨0, 2, 1, .unknown, .jump 0⟩] = false := by
  decide +kernel

-- BT defines CF, so a subsequent JE cannot read ZF.
example : CFG.check (object [0x48, 0x0f, 0xa3, 0xca, 0x74, 1, 0xc3, 0xc3]) [
    ⟨0, 4, 2, .unknown, .op (.bitTest64 .rdx .rcx)⟩,
    ⟨4, 2, 1, .carry, .branch .e 7⟩,
    ⟨6, 1, 0, .unknown, .ret⟩, ⟨7, 1, 0, .unknown, .ret⟩] = false := by decide +kernel

/-- info: 'Silmaril.X86.PureLeaf.CFG.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CFG.check_sound

end CFGChecks
