module

public import Silmaril.X86.FramedLeaf.Defs
public import Silmaril.X86.PureLeaf.Contract.Defs

/-! # Runtime premises and observations for standard-frame leaf certificates

The entry premises are `PureLeaf.EntryMapped` and `PureLeaf.CallReady`, plus
`FrameReady` for the slot that the prologue writes. The trace `AccessReturn`
records the exact data accesses of every step before the first return:
`PureLeaf.FirstReturn` is its case with no access before the return. -/

@[expose] public section

namespace Silmaril.X86.FramedLeaf

open Silmaril.X86.PureLeaf (FunctionObject RegisterOp EntryMapped CallReady evalRegisterOps)
open Silmaril.X86.MemEvent (Event extAccesses)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.Process (Memory)

/-- The eight bytes below the entry stack pointer, where `push rbp` saves the
caller's RBP. -/
def frameSlot (m : MState) : Nat := (m.core.read .rsp - 8#64).toNat

/-- The frame slot is readable and writable, and apart from the function bytes,
so the push cannot change an instruction that is fetched later. -/
structure FrameReady (f : FunctionObject) (bias : Nat) (m : MState) : Prop where
  writable : m.memory.Permitted .write (frameSlot m) 8
  readable : m.memory.Permitted .read (frameSlot m) 8
  apart : frameSlot m + 8 ≤ (f.atBias bias).base ∨
    (f.atBias bias).base + f.body.length ≤ frameSlot m

/-- A first-return trace whose steps before the return make exactly the listed
data accesses, in order. The return reads eight bytes at `slot`. Instruction
fetch is tracked separately from data accesses. -/
inductive AccessReturn (exit : Word) (slot : Nat) :
    List (List Event) → MState → MState → Prop where
  | ret {m final : MState} {len : Nat}
      (fetched : Ext.fetch m.memory m.core.rip.toNat = .decoded .ret len)
      (accesses : extAccesses .ret m.core len = [⟨.load, slot, 8, false⟩])
      (returned : Ext.step exit m = .returned final) : AccessReturn exit slot [] m final
  | next {events : List Event} {rest : List (List Event)} {m next final : MState}
      {i : Ext.Instr} {len : Nat}
      (fetched : Ext.fetch m.memory m.core.rip.toNat = .decoded i len)
      (nonreturn : i ≠ .ret)
      (fallthrough : next.core.rip = m.core.rip + BitVec.ofNat 64 len)
      (accesses : extAccesses i m.core len = events)
      (retired : Ext.step exit m = .retired next)
      (tail : AccessReturn exit slot rest next final) :
      AccessReturn exit slot (events :: rest) m final

/-- The accesses before the return: the push stores the frame slot, the `mov`
and the `n` body operations access no data, and the pop loads the slot. -/
def accesses (m : MState) (n : Nat) : List (List Event) :=
  [⟨.store, frameSlot m, 8, false⟩] :: [] ::
    (List.replicate n [] ++ [[⟨.load, frameSlot m, 8, false⟩]])

/-- The registers that the body starts from: RSP and RBP both address the
frame slot. -/
def enter (s : State) : State :=
  (s.write .rsp (s.read .rsp - 8#64)).write .rbp (s.read .rsp - 8#64)

/-- Memory from the prologue onwards: the frame slot holds the caller's RBP.
The epilogue reads it and leaves it in place. -/
def savedMemory (m : MState) : Memory :=
  { m.memory with
    bytes := Memory.install m.memory.bytes (frameSlot m) (encodeWords [m.core.read .rbp]) }

/-- The complete modeled ABI state at the return: the body's register and flag
effects, RBP restored, the return word popped and RIP at the exit. -/
def finish (m : MState) (exit : Word) (s : State) : MState :=
  ⟨{ (s.write .rbp (m.core.read .rbp)).write .rsp (m.core.read .rsp + 8#64) with rip := exit },
    savedMemory m⟩

/-- The strong contract couples the access trace to the full ABI state. -/
def Correct (f : FunctionObject) (ops : List RegisterOp) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit → FrameReady f bias m →
    AccessReturn exit (m.core.read .rsp).toNat (accesses m ops.length) m
      (finish m exit (evalRegisterOps ops (enter m.core)))

/-- Project a return to its i32 result, the restored RBP, and memory that
changed only in the frame slot. -/
def ResultCorrect (f : FunctionObject) (result : State → BitVec 32) : Prop :=
  ∀ {bias m exit}, EntryMapped f bias m → CallReady m exit → FrameReady f bias m →
    ∃ final, Ext.Returns exit m final ∧
      Memory.WritesOnly m.memory final.memory (frameSlot m) 8 ∧
      final.core.read .rbp = m.core.read .rbp ∧
      (final.core.read .rax).setWidth 32 = result m.core

end Silmaril.X86.FramedLeaf
