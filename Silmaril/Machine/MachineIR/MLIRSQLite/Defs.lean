module

public import Silmaril.SSA.MLIR.SQLite.Defs
public import Silmaril.Machine.MachineIR.SQLite
public import Silmaril.Machine.Region.X86.SqliteStrLength.Defs
public import Silmaril.X86.Ext.Store

/-! SQLite MLIR and x86 use different memory representations. Relate just
the bytes needed on the executed path. -/

@[expose] public section
namespace Silmaril.Machine.MachineIR.MLIRSQLite

open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite
open Silmaril.X86 (Word)

/-- Permission for the complete window, and agreement on the input bytes
at its unwrapped address. This says nothing about any result register. -/
def Readable (m : Silmaril.Process.Memory) (g : Grants) (h : Heap)
    (t : CallsABI.Ty) (p : Word) (off : Nat) : Prop :=
  Allowed g.reads t p off ∧
    m.readBytes (p.toNat + off) (byteCount t) =
      some ((bytes h (window t p off)).map UInt8.toBitVec)

/-- MOV EAX, 3054001 at 0x13820. -/
def versionMov : Row :=
  ⟨[0xb8, 0xb1, 0x99, 0x2e, 0], .bir {
    stmts := [], regs := [(.rax, .imm 3054001)]
    flags := .entry, rip := .add .rip (.imm 5) }⟩

/-- The input and output instructions of memjrnlFileSize at 0x120b0. -/
def sizeLoad : Row :=
  ⟨[0x48, 0x8b, 0x47, 0x18], .bir {
    stmts := [.load 8 (.add (.reg .rdi) (.imm 24))], regs := [(.rax, .v 0)]
    flags := .entry, rip := .add .rip (.imm 4) }⟩

def sizeStore : Row :=
  ⟨[0x48, 0x89, 0x06], .bir {
    stmts := [.store 8 (.reg .rsi) (.reg .rax)], regs := []
    flags := .entry, rip := .add .rip (.imm 3) }⟩

/-- Reuse the XOR and RET summaries of the str_length table. -/
def zeroRow : Row := (SQLite.lengthTest[0]'(by decide)).2
def retRow : Row := (SQLite.lengthTest[4]'(by decide)).2

def versionCode := versionMov.bytes ++ retRow.bytes
def sizeCode := sizeLoad.bytes ++ sizeStore.bytes ++ zeroRow.bytes ++ retRow.bytes

def saved (s : State) (ret : Word) : Prop :=
  s.memory.readBytes (s.cpu.core.read .rsp).toNat 8 =
    some (Silmaril.Machine.LittleEndian.encodeWords [ret])

/-- The out-parameter may overlap the input. Exclude overwriting executable
bytes or the saved return address. -/
def OutputSafe (s : State) (g : Grants) : Prop :=
  let out := s.cpu.core.read .rsi
  Allowed g.writes .i64 out 0 ∧ s.memory.Permitted .write out.toNat 8 ∧
    (Span.mk s.cpu.core.rip.toNat sizeCode.length).disjoint ⟨out.toNat, 8⟩ ∧
    (Span.mk (s.cpu.core.read .rsp).toNat 8).disjoint ⟨out.toNat, 8⟩

end Silmaril.Machine.MachineIR.MLIRSQLite
