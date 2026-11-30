module

import Silmaril.X86.PureLeaf.Thms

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

/-- info: 'Silmaril.X86.PureLeaf.Correct.observational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correct.observational
