module

public import Silmaril.Machine.MachineIR.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Thms

/-! # Validated MachineIR retirements at the Sail memory interface -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Retirement

open Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.Bir9 (Block Env Stmt)
open Silmaril.X86.Ext (leValue leBytes)
open MachineIR (State Code)

/-- All backing bytes, including those that are currently inaccessible.
Permission and fetch checks stay with the instruction interpreter. -/
def heap (m : Process.Memory) : Mem := m.bytes.get?

def entry (s : State) : Env := ⟨s.cpu.core, [], s.memory, fun _ => 0⟩

def retire (s : State) (b : Block) (v : Env) : State :=
  ⟨{ s.cpu with core := (b.state v).core }, v.mem⟩

/-- The same checks as MachineIR.checkedWith, before entering a BIR block. -/
def admitted (code : Code) (s : State) (b : Block) : Prop :=
  ∃ row i, code s.cpu.core.rip = some row ∧ MachineIR.fetch s = .ok (i, row.bytes) ∧
    MachineIR.validate row.bytes row.op ∧ row.op = .bir b

/-- Structural coverage, independently checkable from the table. -/
def symbolic (code : Code) : Prop :=
  ∀ pc row, code pc = some row → ∃ b, row.op = .bir b

def localOnly : Stmt → Prop
  | .cond .. | .align .. | .chk .. | .trap => True
  | _ => False

/-- Loads use the reply supplied by Sail. The process mirror maintains the
address space for permission checks, writes and instruction revalidation. -/
inductive Effect (v : Env) : Stmt → XEvent Unit → Env → Prop
  | load {k a bs} : v.mem.Permitted .read (a.den v).toNat k → bs.length = k →
      Effect v (.load k a) (.load () (a.den v).toNat bs) (v.push (BitVec.ofNat 64 (leValue bs)))
  | pop {a bs w} : v.mem.Permitted .read (a.den v).toNat 8 → bs.length = 8 →
      Silmaril.X86.wordOfBytes? bs = some w →
      Effect v (.pop a) (.load () (a.den v).toNat bs) (v.push w)
  | store {k a x m} : v.mem.writeBytes (a.den v).toNat (leBytes (x.den v) k) = some m →
      Effect v (.store k a x) (.store () (a.den v).toNat (leBytes (x.den v) k)) { v with mem := m }
  | push {a x m} : v.mem.writeBytes (a.den v).toNat (LittleEndian.encodeWords [x.den v]) = some m →
      Effect v (.push a x) (.store () (a.den v).toNat (LittleEndian.encodeWords [x.den v])) { v with mem := m }

inductive Cursor where
  | boundary (remaining : Nat) (snapshot : State)
  | inside (remaining : Nat) (snapshot : State) (block : Block) (todo : List Stmt) (env : Env)

def Cursor.memory : Cursor → Process.Memory
  | .boundary _ s => s.memory
  | .inside _ _ _ _ v => v.mem

inductive Private (code : Code) : Cursor → Cursor → Prop
  | enter {k s b} : admitted code s b →
      Private code (.boundary (k + 1) s) (.inside k s b b.stmts (entry s))
  | compute {k s b st todo v v'} : localOnly st → st.run v = .ok v' →
      Private code (.inside k s b (st :: todo) v) (.inside k s b todo v')
  | leave {k s b v} : Private code (.inside k s b [] v) (.boundary k (retire s b v))

inductive Issue : Cursor → XEvent Unit → Cursor → Prop
  | data {k s b st todo v e v'} : Effect v st e v' →
      Issue (.inside k s b (st :: todo) v) e (.inside k s b todo v')

/-- A single hardware thread, as in MachineIR's bounded sequential interpreter. -/
def program (code : Code) : Control.Program V2.X86.x86Interface Unit Cursor where
  silent c _ d := Private code c d
  issue c t cmd r d := ∃ e, Control.Observes t cmd r e ∧ Issue c e d

/-- PUSH RAX. There is a one-byte executable mapping and an eight-byte
writable stack slot. The stack bytes initially have no backing. -/
def pushState : State :=
  let regs : Silmaril.X86.Reg → BitVec 64 := fun r => if r = .rsp then 24 else 7
  let core : Silmaril.X86.State := { regs, rip := 0, flags := ⟨none, none, none, none, none, none⟩ }
  ⟨⟨core, fun _ => 0, .reset⟩, ⟨[⟨0, 1, ⟨true, false, true⟩⟩, ⟨16, 8, ⟨true, true, false⟩⟩],
    (∅ : Process.ByteMemory).insert 0 0x50⟩⟩

def pushBlock : Block where
  stmts := [.push (.sub (.reg .rsp) (.imm 8)) (.reg .rax)]
  regs := [(.rsp, .sub (.reg .rsp) (.imm 8))]
  flags := .entry
  rip := .add .rip (.imm 1)

def pushTable : MachineIR.Table := [(0, ⟨[0x50], .bir pushBlock⟩)]

def pushed : List Byte := [7, 0, 0, 0, 0, 0, 0, 0]

end Silmaril.Machine.MemInterface.V2.Sail.Retirement
