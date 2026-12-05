module

public import Silmaril.Elf.Corpus.SqliteMaurer.Defs
public import Silmaril.Elf.Corpus.SqliteStateOps.Thms
public import Silmaril.Elf.Corpus.SqliteMutex.Unlock.Thms
public import Silmaril.Elf.BindEq.Thms
public import Silmaril.Elf.Link.ElfBind.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteMaurer

open Silmaril.Elf Silmaril.Elf.Corpus Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So (F parses)
open Silmaril.Process Silmaril.Process.Mt

theorem slots (p : MaurerSqlite.Layout)
    (pinned : p.base .config = SqliteStateOps.configBase) :
    p.address MaurerSqlite.sharedCache.start = SqliteStateOps.sharedCacheSlot ∧
    p.address MaurerSqlite.mutexEnterCallback.start = SqliteStateOps.mutexEnterSlot ∧
    p.address MaurerSqlite.mutexLeaveCallback.start = SqliteMutex.slot.toNat := by
  change p.base .config + 0x14c = _ ∧ p.base .config + 0x80 = _ ∧ p.base .config + 0x90 = _
  rw [pinned]
  exact ⟨rfl, rfl, rfl⟩

theorem loaded_of_roLoaded {m : Memory}
    (placement : Link.ElfBind.Placement F 0) (loaded : Link.ElfBind.RoLoaded F 0 m) :
    Loaded m := by
  have fetch {v : Nat} {bs : List Silmaril.X86.Byte} (code : CodeAt F v bs) :
      m.fetchBytes v bs.length = some bs := by
    have ⟨h, address, _⟩ := Link.ElfBind.code_loaded ((BindEq.codeAt_iff F _ v bs parses (by decide +kernel)).mpr code)
      placement loaded
    rw [address] at h
    simpa using h
  exact ⟨
    X86.Decompile.Region.loadedIn_of_fetchBytes (by decide) (fetch SqliteStateOps.sharedCache_code),
    X86.Decompile.Region.loadedIn_of_fetchBytes (by decide) (fetch SqliteStateOps.mutexEnter_code),
    X86.Decompile.Region.loadedIn_of_fetchBytes (by decide) (fetch SqliteMutex.code_at),
    fetch SqliteMutex.Unlock.code.1, fetch SqliteMutex.Unlock.code.2⟩

end Silmaril.Proofs.Elf.Corpus.SqliteMaurer
