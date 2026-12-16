module

public import Silmaril.Elf.Corpus.SqliteNativeCompilers.GccStrLengthFile.CFG.Thms
public import Silmaril.Elf.Corpus.SqliteNativeCompilers.Thms
public import Silmaril.Machine.SQLite.LLVMLifting.Thms
import Silmaril.Elf.BindEq.Thms
import Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So.Thms

/-! # Two pinned GCC ELF observations compared with separately emitted Clang IR

The caller supplies a valid placement and a read-only image. These theorems
start at the symbol addresses; they make no claim about dynamic resolution.
-/

public section

namespace Silmaril.Elf.Corpus.SqliteNativeCompilers.LLVMLifting

open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So
open Silmaril.Elf.Link.ElfBind (RoLoaded)
open Silmaril.Machine.Region.X86.SqliteStrLength (ReturnSlot)
open Silmaril.Machine.SQLite.LLVMLifting
open Silmaril.SSA.SQLite.LLVMLifting.Examples (sqlite3_libversion_number)
open Silmaril.SSA.SimpleProfiles (Grants Heap)
open Silmaril.X86

variable {base : Word} {entry final : MState} {W E : Type} (m : Silmaril.SSA.SQLite.CallsABI.Model W E)

/-- The dynamic symbol and code extent are certified by
`GccStrLengthFile.CFG.symbol_code_at`. -/
theorem length_image {obj : Silmaril.SSA.SimpleProfiles.Span} {g : Grants} {h : Heap} (placement : Placement F base.toNat)
    (image : RoLoaded F base entry.memory) (pc : entry.core.rip = base + 0x10060)
    (saved : ReturnSlot entry) (shared : SharedLength entry obj g h) :
    ∃ final, FnContract.FirstReturn Open.isa entry final ∧ LengthAgrees entry final obj g h m := by
  obtain ⟨final, ret, bridge⟩ :=
    GccStrLengthFile.CFG.firstReturn_of_readOnly_image placement image pc saved shared.data_ready
  exact ⟨final, ret, length_of_bridge m shared bridge⟩

theorem length_image_of_firstReturn {obj : Silmaril.SSA.SimpleProfiles.Span} {g : Grants} {h : Heap}
    (placement : Placement F base.toNat) (image : RoLoaded F base entry.memory)
    (pc : entry.core.rip = base + 0x10060) (saved : ReturnSlot entry) (shared : SharedLength entry obj g h)
    (ret : FnContract.FirstReturn Open.isa entry final) :
    LengthAgrees entry final obj g h m :=
  length_of_bridge m shared
    (GccStrLengthFile.CFG.agrees_of_firstReturn placement image pc saved shared.data_ready ret)

theorem version_code_at : CodeAt F 0x13820 libversionNumberCode :=
  Staged.Reader.codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1)
    (by decide +kernel) (by decide +kernel)

theorem version_symbol :
    ∃ s, SymbolAt F .dynsym 311 s ∧
      s.name = sqlite3_libversion_number.name.toUTF8.data.toList.map UInt8.toBitVec ∧
      s.binding = 1 ∧ s.kind = 2 ∧ s.raw.sectionIndex ≠ 0 ∧
      s.raw.value = 0x13820 ∧ s.raw.size = libversionNumberCode.length :=
  ⟨s3_311, ⟨_, parses, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl, rfl⟩

theorem version_image (obj : Silmaril.SSA.SimpleProfiles.Span) (g : Grants) (h : Heap) (placement : Placement F base.toNat)
    (image : RoLoaded F base entry.memory) (pc : entry.core.rip = base + 0x13820)
    (abi : FnContract.AbiEntry entry.core entry.memory) :
    ∃ final, FnContract.FirstReturn Open.isa entry final ∧
      FnContract.AbiReturn entry.core entry.memory final.core ∧
      sqlite3_libversion_number.body.eval obj obj g h m () = some ((final.core.read .rax).setWidth 32) ∧
      final.core.read .rax = 3054001 ∧ final.memory = entry.memory := by
  have loaded := (BindEq.directCall_of_roLoaded' parses rfl rfl version_code_at placement image).1
  obtain ⟨f, ret, kept, value, mem⟩ := libversionNumber_firstReturn loaded pc abi
  exact ⟨f, ret, kept, by rw [value]; rfl, value, mem⟩

end Silmaril.Elf.Corpus.SqliteNativeCompilers.LLVMLifting
