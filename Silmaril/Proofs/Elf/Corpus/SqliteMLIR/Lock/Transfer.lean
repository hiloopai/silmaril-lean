module

public import Silmaril.Elf.Corpus.SqliteMLIR.Lock.Defs
public import Silmaril.Elf.Corpus.SqliteMLIR.Thms
import Silmaril.Elf.BindEq.Thms
import Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So.Thms

public section
namespace Silmaril.Elf.Corpus.SqliteMLIR.Lock.Proofs

open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So
open Silmaril.Elf.Link.ElfBind (RoLoaded)
open Silmaril.Elf.Link.DynElf (blobRead)
open Silmaril.Machine.MachineIR (State Op legacy_retirement)
open Silmaril.X86 (Word)

theorem readsImport : readImport.run (blobRead F) = some (slot, reference) :=
  (Staged.Reader.partIs_of_kbytes K.wf_true K.toByteArray_eq
    (ws := [⟨0, 568⟩, ⟨1109464, 464⟩, ⟨58000, 24⟩, ⟨4632, 24⟩,
      ⟨11352, 6523⟩, ⟨17876, 692⟩, ⟨18568, 96⟩])
    (p := readImport) (v := (slot, reference)) (by decide +kernel)).run

theorem code : CodeAt F 0xfae0 plt.bytes :=
  Staged.Reader.codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1)
    (by decide +kernel) (by decide +kernel)

theorem jumpEval (mid : State) (target off : Word)
    (read : X86.Ext.loadN mid.memory (mid.cpu.core.rip + off) 8 = some target) :
    (jumpOp off).eval mid = .ok (atPC mid target) := by
  simp only [jumpOp, Op.eval, X86.Bir9.Block.run, X86.Bir9.runStmts, X86.Bir9.Stmt.run,
    X86.Bir9.E.den, read]
  rfl

private theorem jump {base target : Word} (mid : State) (pc : mid.cpu.core.rip = base + 0xfae0)
    (fetched : X86.Ext.Loaded mid.memory mid.cpu.core.rip plt.bytes)
    (got : X86.Ext.loadN mid.memory (base + BitVec.ofNat 64 slot.off) 8 = some target) :
    X86.Str9FsXN.step mid.legacy = some (atPC mid target).legacy := by
  have addr : mid.cpu.core.rip + 0xffa78 = base + BitVec.ofNat 64 slot.off := by
    rw [pc, BitVec.add_assoc]
    rfl
  have read : X86.Ext.loadN mid.memory (mid.cpu.core.rip + 0xffa78) 8 = some target := by
    rw [addr]
    exact got
  exact (legacy_retirement (s := mid) (t := atPC mid target) plt (by decide +kernel)
    fetched (jumpEval mid target 0xffa78 read)).1

theorem transfer {base : Word} (s : State) (pc : s.cpu.core.rip = base + 0x15590)
    (place : Placement F base.toNat) (image : RoLoaded F base s.memory) {target : Word}
    (got : X86.Ext.loadN s.memory (base + BitVec.ofNat 64 slot.off) 8 = some target) :
    Machine.Execution.run X86.Str9FsXN.step 2 s.legacy = some (atPC s target).legacy := by
  let mid := atPC s (base + 0xfae0)
  have start : X86.Str9FsXN.step s.legacy = some mid.legacy :=
    Machine.MachineIR.SQLite.mutexEnter_fetched base s pc (pc.symm ▸ (loaded place image).2.2.2)
  have fetched : X86.Ext.Loaded s.memory (base + 0xfae0) plt.bytes :=
    (BindEq.directCall_of_roLoaded' parses rfl rfl code place image).1
  have stop := jump (base := base) (target := target) mid rfl
    (by simpa only [mid, atPC] using fetched) (by simpa only [mid, atPC] using got)
  simp only [Machine.Execution.run, start, stop, Option.bind_some]
  simp only [mid, atPC]

end Silmaril.Elf.Corpus.SqliteMLIR.Lock.Proofs
