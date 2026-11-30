module

public import Silmaril.Elf.Corpus.SqliteStateOps.Defs
public import Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So.Functions.Part0
import Silmaril.Proofs.Elf.Corpus.SqliteStateOps.Execution

public section
namespace Silmaril.Elf.Corpus.SqliteStateOps

open Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So
open Silmaril.Semantics.StateOps
open Silmaril.X86 (MState Word)
open Silmaril.X86.Ext.Wire (Platform step)

theorem config_identity :
    Staged.Reader.PartIs F [⟨1124600, 24⟩, ⟨1170274, 14⟩] (Parse.symbol sh27 1124600) s26_8 ∧
    s26_8.name = "sqlite3Config".toUTF8.data.toList.map UInt8.toBitVec ∧
    s26_8.raw.info = 1 ∧ s26_8.raw.sectionIndex = 23 ∧
    s26_8.raw.value = configBase ∧ s26_8.raw.size = configSize :=
  ⟨Staged.Reader.partIs_of_kbytes K.wf_true K.toByteArray_eq (by decide +kernel), by decide +kernel⟩

theorem sharedCache_identity :
    Staged.Reader.PartIs F [⟨7848, 24⟩, ⟨11619, 28⟩] (Parse.symbol sh4 7848) s3_200 ∧
    s3_200.name = sharedCacheSite.caller.toUTF8.data.toList.map UInt8.toBitVec ∧
    s3_200.kind = 2 ∧ s3_200.raw.value = sharedCacheRegion.base ∧
    s3_200.raw.size = sharedCacheRegion.bytes.length :=
  ⟨sym_3_200, by decide +kernel⟩

theorem mutexEnter_identity :
    Staged.Reader.PartIs F [⟨11256, 24⟩, ⟨11456, 20⟩] (Parse.symbol sh4 11256) s3_342 ∧
    s3_342.name = mutexEnterSite.caller.toUTF8.data.toList.map UInt8.toBitVec ∧
    s3_342.kind = 2 ∧ s3_342.raw.value = mutexEnterRegion.base ∧
    s3_342.raw.size = mutexEnterRegion.bytes.length :=
  ⟨sym_3_342, by decide +kernel⟩

theorem sharedCache_code : CodeAt F sharedCacheRegion.base sharedCacheRegion.bytes :=
  Staged.Reader.codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1)
    (by decide +kernel) (by decide +kernel)

theorem mutexEnter_code : CodeAt F mutexEnterRegion.base mutexEnterRegion.bytes :=
  Staged.Reader.codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph1)
    (by decide +kernel) (by decide +kernel)

theorem sharedCache_checked :
    sharedCacheSite.check configLayout Nat.add recognize =
      some ⟨[⟨sharedCacheSlot, 4, .write⟩], none⟩ := by decide +kernel

theorem mutexEnter_checked :
    mutexEnterSite.check configLayout Nat.add recognize =
      some ⟨[⟨mutexEnterSlot, 8, .read⟩], some .tail⟩ := by decide +kernel

theorem mutexEnter_open :
    mutexEnterSite.openPort "sqlite3_mutex_enter@ff55" =
      some ⟨"sqlite3_mutex_enter@ff55", ("sqlite3_mutex_enter", 0xff55), none⟩ := rfl

/-- The selected store retires and satisfies the sequential byte-frame contract. -/
theorem sharedCache_step {platform : Platform} {exit : Word} {before : MState}
    (loaded : sharedCacheRegion.LoadedIn before.memory)
    (pc : before.core.rip = BitVec.ofNat 64 sharedCacheSite.address)
    (writable : before.memory.Permitted .write sharedCacheSlot 4) :
    ∃ after, step platform exit before = .retired after ∧ sharedCacheWrite before after :=
  Proofs.Elf.Corpus.SqliteStateOps.sharedCache_step sharedCache_checked loaded pc writable

end Silmaril.Elf.Corpus.SqliteStateOps
