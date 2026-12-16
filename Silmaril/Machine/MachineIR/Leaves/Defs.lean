module

public import Silmaril.Machine.MachineIR.SQLite
public import Silmaril.X86.Ext.Store

/-! The pure and out-parameter leaves of the default SQLite 3.54.1 build.
The byte tables and their symbolic summaries are independent inputs to
the validator. No ELF or target-specific source inclusion is needed. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.Leaves
open Silmaril.X86 (Word Byte Reg)
open Silmaril.Process (Memory)

def ret : Row := (SQLite.lengthTest[4]'(by decide)).2
def zero : Row := (SQLite.lengthTest[0]'(by decide)).2

def version : Row := ⟨[0xb8, 0xb1, 0x99, 0x2e, 0x00], .bir {
  stmts := [], regs := [(.rax, .imm 3054001)], flags := .entry, rip := .add .rip (.imm 5) }⟩

def load : Row := ⟨[0x48, 0x8b, 0x47, 0x18], .bir {
  stmts := [.load 8 (.add (.reg .rdi) (.imm 24))], regs := [(.rax, .v 0)]
  flags := .entry, rip := .add .rip (.imm 4) }⟩

def store : Row := ⟨[0x48, 0x89, 0x06], .bir {
  stmts := [.store 8 (.reg .rsi) (.reg .rax)], regs := []
  flags := .entry, rip := .add .rip (.imm 3) }⟩

def versionTable : Table := [(0x13820, version), (0x13825, ret)]

def sizeTable : Table :=
  [(0x120b0, load), (0x120b4, store), (0x120b7, zero), (0x120b9, ret)]

def bytes (table : Table) : List Byte := table.flatMap (fun r => r.2.bytes)

def saved (s : State) : Option Word :=
  (s.memory.readBytes (s.cpu.core.read .rsp).toNat 8).bind Silmaril.X86.wordOfBytes?

/-- An independently fetched execution and its return observation.
The code is position-independent. RFLAGS are caller-saved. -/
def Returns (s t : State) (steps : Nat) (pc result : Word) : Prop :=
  Execution.run Silmaril.X86.Str9FsXN.step steps s.legacy = some t.legacy ∧
  t.cpu.core.rip = pc ∧ t.cpu.core.read .rsp = s.cpu.core.read .rsp + 8 ∧
  t.cpu.core.read .rax = result ∧ t.cpu.mxcsr = s.cpu.mxcsr ∧ t.cpu.xmm = s.cpu.xmm ∧
  t.cpu.core.fsBase = s.cpu.core.fsBase ∧
  ∀ r : Reg, r ≠ .rax → r ≠ .rsp → t.cpu.core.read r = s.cpu.core.read r

/-- The output may alias the input. Only the code and return slot are
protected from the eight-byte write. -/
def protectedSpan (out start : Word) (size : Nat) : Prop :=
  start.toNat + size ≤ out.toNat ∨ out.toNat + 8 ≤ start.toNat
  deriving Decidable

def lengthSteps (s : State) : Nat := if s.cpu.core.read .rdi = 0 then 4 else 5

/-- Use the established field and truncation from the SQLite x86 region. -/
def lengthResult (s : State) : Option Word :=
  let p := s.cpu.core.read .rdi
  if p = 0 then some 0 else
    (Region.X86.SqliteStrLength.field s.memory p).map Region.X86.SqliteStrLength.zeroExtendLength

end Silmaril.Machine.MachineIR.Leaves
