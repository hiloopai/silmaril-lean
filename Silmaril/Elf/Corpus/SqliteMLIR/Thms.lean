module

public import Silmaril.Machine.MachineIR.MLIRSQLite.Thms
public import Silmaril.Elf.Corpus.SqliteNativeCompilers.LLVMLifting.Thms
import Silmaril.Elf.BindEq.Thms
import Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So.Thms

/-! Bind the ordered MLIR examples to the existing SQLite 3.54.1 ELF pin.
The two public queries already have dynamic symbol and image certificates.
The two local entries are identified by the unstripped symbol table. -/

public section
namespace Silmaril.Elf.Corpus.SqliteMLIR

open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So
open Silmaril.Elf.Link.ElfBind (RoLoaded)
open Silmaril.Machine.MachineIR.MLIRSQLite
open Silmaril.Machine.MachineIR.SQLite (mutexEnter)

theorem version_code : CodeAt F 0x13820 versionCode :=
  SqliteNativeCompilers.LLVMLifting.version_code_at

theorem size_code : CodeAt F 0x120b0 sizeCode :=
  Staged.Reader.codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1)
    (by decide +kernel) (by decide +kernel)

theorem mutex_code : CodeAt F 0x15590 mutexEnter.bytes :=
  Staged.Reader.codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1)
    (by decide +kernel) (by decide +kernel)

theorem size_symbol :
    ∃ s, SymbolAt F .symtab 91 s ∧
      s.name = "memjrnlFileSize".toUTF8.data.toList.map UInt8.toBitVec ∧
      s.binding = 0 ∧ s.kind = 2 ∧ s.raw.sectionIndex ≠ 0 ∧
      s.raw.value = 0x120b0 ∧ s.raw.size = sizeCode.length ∧ CodeAt F s.raw.value sizeCode :=
  ⟨s26_91, ⟨_, parses, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl, rfl, size_code⟩

theorem mutex_symbol :
    ∃ s, SymbolAt F .symtab 166 s ∧
      s.name = "pthreadMutexEnter".toUTF8.data.toList.map UInt8.toBitVec ∧
      s.binding = 0 ∧ s.kind = 2 ∧ s.raw.sectionIndex ≠ 0 ∧
      s.raw.value = 0x15590 ∧ s.raw.size = mutexEnter.bytes.length ∧ CodeAt F s.raw.value mutexEnter.bytes :=
  ⟨s26_166, ⟨_, parses, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl, rfl, mutex_code⟩

variable {base : X86.Word} {m : Process.Memory}

/-- At any valid placement the read-only image supplies precisely the
code premises of the four machine theorems. Data, stack and external
binding premises remain with the caller. -/
theorem loaded (place : Placement F base.toNat) (image : RoLoaded F base m) :
    X86.Ext.Loaded m (base + 0x10060) Machine.Region.X86.SqliteStrLength.code ∧
    X86.Ext.Loaded m (base + 0x13820) versionCode ∧
    X86.Ext.Loaded m (base + 0x120b0) sizeCode ∧
    X86.Ext.Loaded m (base + 0x15590) mutexEnter.bytes :=
  ⟨(SqliteNativeCompilers.GccStrLengthFile.fetch_of_readOnly_image place image).1,
    (BindEq.directCall_of_roLoaded' parses rfl rfl version_code place image).1,
    (BindEq.directCall_of_roLoaded' parses rfl rfl size_code place image).1,
    (BindEq.directCall_of_roLoaded' parses rfl rfl mutex_code place image).1⟩

end Silmaril.Elf.Corpus.SqliteMLIR
