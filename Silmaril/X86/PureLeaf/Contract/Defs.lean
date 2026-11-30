module

public import Silmaril.X86.PureLeaf.Defs
public import Silmaril.X86.MemEvent.Defs

/-! # Runtime premises and observations for register-only leaf certificates -/

@[expose] public section

namespace Silmaril.X86.PureLeaf

open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.X86.MemEvent (extAccesses)

/-- Bind the object bytes to the initial instruction pointer and executable
memory, under a nonwrapping lower-canonical placement. -/
structure EntryMapped (f : FunctionObject) (bias : Nat) (m : MState) : Prop where
  fits : (f.atBias bias).base + f.body.length < 2 ^ 47
  rip : m.core.rip = BitVec.ofNat 64 (f.atBias bias).base
  loaded : (f.atBias bias).LoadedIn m.memory

/-- Frame-free SysV entry and the one readable, backed little-endian return
slot. The theorem ends on the return instruction itself. -/
structure CallReady (m : MState) (exit : Word) : Prop where
  aligned : (m.core.read .rsp).toNat % 16 = 8
  stackFits : (m.core.read .rsp).toNat + 8 < 2 ^ 47
  exitFits : exit.toNat < 2 ^ 47
  returnSlot : m.memory.readBytes (m.core.read .rsp).toNat 8 = some (encodeWords [exit])

/-- The instructions retired before the first near RET have empty data
access lists. The return reads exactly eight bytes at the entry stack pointer.
Instruction fetch is tracked separately from data accesses. -/
inductive FirstReturn (exit : Word) (slot : Nat) : Nat → MState → MState → Prop where
  | ret {m final : MState} {len : Nat}
      (fetched : Ext.fetch m.memory m.core.rip.toNat = .decoded .ret len)
      (accesses : extAccesses .ret m.core len = [⟨.load, slot, 8, false⟩])
      (returned : Ext.step exit m = .returned final) : FirstReturn exit slot 0 m final
  | next {n : Nat} {m next final : MState} {i : Ext.Instr} {len : Nat}
      (fetched : Ext.fetch m.memory m.core.rip.toNat = .decoded i len)
      (nonreturn : i ≠ .ret)
      (fallthrough : next.core.rip = m.core.rip + BitVec.ofNat 64 len)
      (accesses : extAccesses i m.core len = [])
      (retired : Ext.step exit m = .retired next)
      (tail : FirstReturn exit slot n next final) : FirstReturn exit slot (n + 1) m final

/-- ABI state after the IR value is installed and the return word is popped.
This accounts for every modeled register, all six status flags, FS base and
the entire memory. -/
def finish (m : MState) (exit : Word) (v : Accumulator) : MState :=
  ⟨{ ((m.core.write .rax v.rax).write .rsp (m.core.read .rsp + 8#64)) with
      rip := exit, flags := v.flags }, m.memory⟩

def Program.final (p : Program) (m : MState) (exit : Word) : MState :=
  finish m exit (p.eval ((m.core.read .rdi).setWidth 32) m.core.flags)

/-- The strong contract couples the first-return trace to the full ABI state. -/
def Correct (f : FunctionObject) (p : Program) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit →
    FirstReturn exit (m.core.read .rsp).toNat p.ops.length m (p.final m exit)

/-- A client may observe only the 32-bit result at return and unchanged memory.
The result has no input dependency on flags or on incoming RAX. -/
def Observational (f : FunctionObject) (p : Program) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit →
    ∃ final, Ext.Returns exit m final ∧ final.memory = m.memory ∧
      (final.core.read .rax).setWidth 32 =
        p.result ((m.core.read .rdi).setWidth 32)

end Silmaril.X86.PureLeaf
