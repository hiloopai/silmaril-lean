module

public import Silmaril.Elf.Link.Dyn.Elf.Defs
public import Silmaril.Machine.MachineIR.SQLite

/-! The first instruction of SQLite's pthread lock PLT entry and the
corresponding versioned import. The dynamic loader supplies the slot value. -/

@[expose] public section
namespace Silmaril.Elf.Corpus.SqliteMLIR.Lock

open Silmaril.Elf.Link.DynElf
open Silmaril.Machine.MachineIR (Row Op State)
open Silmaril.X86 (Word)

def jumpOp (off : Word) : Op :=
  .bir { stmts := [.load 8 (.add .rip (.imm off))], regs := [], flags := .entry, rip := .v 0 }

/-- RIP-relative indirect jump at 0xfae0. The next instruction is six
bytes ahead, giving an effective displacement of 0xffa78. -/
def plt : Row :=
  ⟨[0xff, 0x25, 0x72, 0xfa, 0x0f, 0x00], jumpOp 0xffa78⟩

def slot : Elf.Rela := ⟨0x10f558, 7, 66, 0⟩

def reference : Elf.Ref :=
  ⟨"pthread_mutex_lock".toUTF8.data.toList.map UInt8.toNat, false,
    some ⟨"GLIBC_2.2.5".toUTF8.data.toList.map UInt8.toNat, 157882997, false⟩⟩

/-- Zero-based relocation index in DT_JMPREL. Read the name and version
from the referenced dynamic symbol. -/
def readImport : Rd (Elf.Rela × Elf.Ref) := do
  let dynamic ← Elf.dynInfo
  let start ← Rd.ofOption (dynamic.tagOff Elf.DT_JMPREL)
  Rd.guard (171 < (dynamic.tag Elf.DT_PLTRELSZ).getD 0 / 24)
  let entry ← Elf.rela (start + 24 * 171)
  let symbol ← Elf.refOf dynamic entry.sym
  pure (entry, symbol)

def atPC (s : State) (pc : Word) : State :=
  { s with cpu := { s.cpu with core := { s.cpu.core with rip := pc } } }

end Silmaril.Elf.Corpus.SqliteMLIR.Lock
