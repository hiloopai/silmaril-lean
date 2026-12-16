module

public import Silmaril.Elf.Corpus.SqliteMLIR.Lock.Defs
public import Silmaril.Elf.Corpus.SqliteMLIR.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteMLIR.Lock.Transfer

/-! Versioned import and conditional transfer through the pinned lock
PLT. A word in the slot alone cannot identify the provider. -/

public section
namespace Silmaril.Elf.Corpus.SqliteMLIR.Lock

open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So
open Silmaril.Elf.Link.ElfBind (RoLoaded)
open Silmaril.Elf.Link.DynElf (blobRead)
open Silmaril.Machine.MachineIR (State validate legacyRow)
open Silmaril.SSA.SQLite
open Silmaril.X86 (Word)

/-- The file requests a strong, versioned lock symbol at this slot. -/
theorem readsImport : readImport.run (blobRead F) = some (slot, reference) :=
  Proofs.readsImport

theorem matchesCall :
    ∃ name : String, CallsABI.lockSite.decl.target = .foreign name ∧
      reference.name = name.toUTF8.data.toList.map UInt8.toNat :=
  ⟨"pthread_mutex_lock", rfl, rfl⟩

theorem code : CodeAt F 0xfae0 plt.bytes := Proofs.code

theorem checked : validate plt.bytes plt.op = true ∧ legacyRow plt = true :=
  by decide +kernel

/-- The instruction-level rewrite retains the complete incoming state
apart from RIP. The offset includes the instruction length. -/
theorem jumpEval (s : State) (target off : Word)
    (read : X86.Ext.loadN s.memory (s.cpu.core.rip + off) 8 = some target) :
    (jumpOp off).eval s = .ok (atPC s target) :=
  Proofs.jumpEval s target off read

/-- Two fetched instructions reach the address found in the import slot.
A lazy resolver or an interposed provider need not implement the contract. -/
theorem transfer {base : Word} (s : State) (pc : s.cpu.core.rip = base + 0x15590)
    (place : Placement F base.toNat) (image : RoLoaded F base s.memory) {target : Word}
    (got : X86.Ext.loadN s.memory (base + BitVec.ofNat 64 slot.off) 8 = some target) :
    Machine.Execution.run X86.Str9FsXN.step 2 s.legacy = some (atPC s target).legacy :=
  Proofs.transfer s pc place image got

end Silmaril.Elf.Corpus.SqliteMLIR.Lock
