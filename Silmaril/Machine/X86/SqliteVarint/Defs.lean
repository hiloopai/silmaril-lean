module

public import Silmaril.X86.Ext.Machine
public import Silmaril.X86.MemEvent.Defs

/-! Harvard execution of the two SQLite images with the existing x86-64 decoder
and executor. The instruction window and the data address space are independent. -/

@[expose] public section

namespace Silmaril.X86.SqliteVarint

open Silmaril.Process (Memory)

def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

def parse : List Char → Option (List Byte)
  | [] => some []
  | '\n' :: cs => parse cs
  | a :: b :: cs => do
    let x ← digit a
    let y ← digit b
    return BitVec.ofNat 8 (16 * x + y) :: (← parse cs)
  | [_] => none

def lengthImage : List Byte :=
  (parse (include_str "../../../../tools/ghidra-varint/length.hex").toList).getD []

def codecImage : List Byte :=
  (parse (include_str "../../../../tools/ghidra-varint/codec/codec.hex").toList).getD []

def instruction (image : List Byte) (pc : Word) : Option (Ext.Instr × Nat) :=
  Ext.decode ((image.drop pc.toNat).take maxInstrLength)

/-- Save both sides of each executed instruction for data-access projection. -/
structure Frame where
  before : MState
  instr : Ext.Instr
  size : Nat
  after : MState

/-- Success requires a decoded RET, a successful native pop and the designated
target. These leaves have no inner returns. Reject all other exits and faults. -/
def run (image : List Byte) (link : Word) : Nat → MState → Option (List Frame × MState)
  | 0, _ => none
  | fuel + 1, s =>
    match instruction image s.core.rip with
    | none => none
    | some (i, n) =>
      match Ext.exec i s.core s.memory n with
      | .ok core mem =>
        let t := MState.mk core mem
        let f := Frame.mk s i n t
        if i = .ret then
          if core.rip = link then some ([f], t) else none
        else (run image link fuel t).map fun (fs, u) => (f :: fs, u)
      | _ => none

def eax (s : State) : UInt64 :=
  ((s.read .rax).toNat % 2^32).toUInt64

/-- Ordinary readable stack linkage at the length ABI's RSP. -/
def Linked (m : Memory) (link : Word) : Prop :=
  (m.readBytes 8 8).bind wordOfBytes? = some link

/-- A minimal caller demonstrating that the linkage assumption is inhabited. -/
def stack (link : Word) : Memory :=
  ⟨[⟨8, 8, ⟨true, false, false⟩⟩],
   Memory.install {} 8 (Silmaril.Machine.LittleEndian.encodeWords [link])⟩

def accesses (fs : List Frame) : List MemEvent.Event :=
  fs.flatMap fun f => MemEvent.extAccesses f.instr f.before.core f.size

end Silmaril.X86.SqliteVarint
