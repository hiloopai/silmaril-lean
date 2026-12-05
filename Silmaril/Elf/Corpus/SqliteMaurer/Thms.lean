module

public import Silmaril.Elf.Corpus.SqliteMaurer.Defs
public import Silmaril.Elf.Corpus.SqliteMaurer.Client.Thms
public import Silmaril.Elf.Corpus.SqliteStateOps.Thms
public import Silmaril.Elf.Corpus.SqliteMutex.Unlock.Thms
public import Silmaril.Elf.Link.ElfBind.Defs
public import Silmaril.Process.Mt.MaurerSqlite.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Layout
import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.Refinement

public section

namespace Silmaril.Elf.Corpus.SqliteMaurer

open Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So (F s26_8)
open Silmaril.Elf.Corpus.SqliteMutex
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core Env)
open Silmaril.X86 (Word)

theorem config_layout :
    MaurerSqlite.configBase = SqliteStateOps.configBase ∧
    MaurerSqlite.size .config = SqliteStateOps.configSize := ⟨rfl, rfl⟩

/-- The staged `sqlite3Config` symbol has the address and extent used by Step 1. -/
theorem pinned_config_symbol :
    s26_8.raw.value = MaurerSqlite.configBase ∧ s26_8.raw.size = MaurerSqlite.size .config :=
  SqliteStateOps.config_identity.2.2.2.2

theorem slots (p : MaurerSqlite.Layout)
    (pinned : p.base .config = SqliteStateOps.configBase) :
    p.address MaurerSqlite.sharedCache.start = SqliteStateOps.sharedCacheSlot ∧
    p.address MaurerSqlite.mutexEnterCallback.start = SqliteStateOps.mutexEnterSlot ∧
    p.address MaurerSqlite.mutexLeaveCallback.start = SqliteMutex.slot.toNat :=
  Proofs.Elf.Corpus.SqliteMaurer.slots p pinned

/-- The executable spans come from the staged SQLite ELF. The relocation names
the provider interface for the last jump in the unlock path. -/
theorem pinned_elf :
    CodeAt F SqliteStateOps.sharedCacheRegion.base SqliteStateOps.sharedCacheRegion.bytes ∧
    CodeAt F SqliteStateOps.mutexEnterRegion.base SqliteStateOps.mutexEnterRegion.bytes ∧
    CodeAt F SqliteMutex.region.base SqliteMutex.region.bytes ∧
    (CodeAt F Unlock.callbackAddress.toNat Unlock.callbackBytes ∧
      CodeAt F Unlock.pltAddress.toNat Unlock.pltBytes) ∧
    Unlock.readUnlock.run (Silmaril.Elf.Link.DynElf.blobRead F) = some (Unlock.jumpSlot, Unlock.unlockRef) :=
  ⟨SqliteStateOps.sharedCache_code, SqliteStateOps.mutexEnter_code, SqliteMutex.code_at,
    Unlock.code, Unlock.readsUnlock⟩

/-- Load the five executable spans from the ELF's read-only segments at bias zero. -/
theorem loaded_of_roLoaded {m : Memory}
    (placement : Link.ElfBind.Placement F 0) (loaded : Link.ElfBind.RoLoaded F 0 m) :
    Loaded m :=
  Proofs.Elf.Corpus.SqliteMaurer.loaded_of_roLoaded placement loaded

theorem retires_reach {X : Env Unit} {t : Nat} {C : Config} {r : TRec Core}
    {pcs : List Word} {c fin : Core} {out : Memory}
    (live : C.Live (X86.mtX X)) (present : C.th t = some r) (running : r.st = .run c)
    (run : Retires X pcs c C.ms fin out) :
    MtReach (X86.mtX X) sc Prim.table MaurerSqlite.base C (resume C t r fin out) :=
  Proofs.Elf.Corpus.SqliteMaurer.retires_reach live present running run

/-- Three ordinary x86 retirements implement the four-byte Step 1 cache store,
zero the result register, and pop the caller's return address. -/
theorem cache_retire {X : Env Unit} {c : Core} {m : Memory} {ra : Word}
    (ready : ∀ pc ∈ cachePCs, PlainAt X pc) (code : SqliteStateOps.sharedCacheRegion.LoadedIn m)
    (pc : c.core.rip = 0x11730) (stack : stackReturn c m ra)
    (apart : ∀ i < 8, CacheOutside ((c.core.read .rsp).toNat + i))
    (writable : m.Permitted .write SqliteStateOps.sharedCacheSlot 4) :
    ∃ fin m', Retires X cachePCs c m fin m' ∧
      fin.core.rip = ra ∧ fin.core.read .rsp = c.core.read .rsp + 8 ∧ fin.core.read .rax = 0 ∧
      m.writeBytes SqliteStateOps.sharedCacheSlot (le 4 (c.core.read .rdi)) = some m' ∧
      m.WritesWithin m' (fun a => ¬ CacheOutside a) :=
  Proofs.Elf.Corpus.SqliteMaurer.cache_retire ready code pc stack apart writable

theorem cache_refines {X : Env Unit} {c : Core} {m : Memory} {ra : Word}
    {s : MaurerSqlite.ThreadState} {next : Bool → MaurerPGA.Thread MaurerSqlite.size Unit} {t : Nat}
    (pinned : s.placement.base .config = SqliteStateOps.configBase)
    (head : MaurerPGA.head s.cursor = .action (MaurerSqlite.cacheStore (c.core.read .rdi)) next)
    (ready : ∀ pc ∈ cachePCs, PlainAt X pc) (code : SqliteStateOps.sharedCacheRegion.LoadedIn m)
    (pc : c.core.rip = 0x11730) (stack : stackReturn c m ra)
    (apart : ∀ i < 8, CacheOutside ((c.core.read .rsp).toNat + i))
    (writable : m.Permitted .write SqliteStateOps.sharedCacheSlot 4) :
    ∃ fin m', Retires X cachePCs c m fin m' ∧
      fin.core.rip = ra ∧ fin.core.read .rsp = c.core.read .rsp + 8 ∧ fin.core.read .rax = 0 ∧
      m.WritesWithin m' (fun a => ¬ CacheOutside a) ∧
      (MaurerPGA.isa MaurerSqlite.size Unit).step t s m ()
        (.step (s.resume next true) (some [MaurerSqlite.sharedCache.event s.placement .store]) m') :=
  Proofs.Elf.Corpus.SqliteMaurer.cache_refines (slots s.placement pinned).1 head
    ready code pc stack apart writable

/-- Both wrappers' null branch retires TEST, JE and RET with the memory frame of
`MaurerSqlite.mutex_null`. -/
theorem wrapper_null {X : Env Unit} {c : Core} {m : Memory} {ra : Word} (w : Wrapper)
    (ready : ∀ pc ∈ w.returnPCs, PlainAt X pc) (code : w.code.LoadedIn m)
    (pc : c.core.rip = w.pc 0) (null : c.core.read .rdi = 0) (stack : stackReturn c m ra) :
    ∃ fin, Retires X w.returnPCs c m fin m ∧
      fin.core.rip = ra ∧ fin.core.read .rsp = c.core.read .rsp + 8 :=
  Proofs.Elf.Corpus.SqliteMaurer.wrapper_null w ready code pc null stack

theorem wrapper_null_refines {X : Env Unit} {c : Core} {m : Memory} {ra : Word} (w : Wrapper)
    {s : MaurerSqlite.ThreadState} {next : Bool → MaurerPGA.Thread MaurerSqlite.size Unit} {t : Nat}
    (head : MaurerPGA.head s.cursor = .action (MaurerSqlite.mutexCall w.prim 0) next)
    (ready : ∀ pc ∈ w.returnPCs, PlainAt X pc) (code : w.code.LoadedIn m)
    (pc : c.core.rip = w.pc 0) (null : c.core.read .rdi = 0) (stack : stackReturn c m ra) :
    ∃ fin, Retires X w.returnPCs c m fin m ∧
      fin.core.rip = ra ∧ fin.core.read .rsp = c.core.read .rsp + 8 ∧
      (MaurerPGA.isa MaurerSqlite.size Unit).step t s m ()
        (.step (s.resume next true) (some []) m) :=
  Proofs.Elf.Corpus.SqliteMaurer.wrapper_null_refines w head ready code pc null stack

/-- Both nonnull paths retire the pinned instructions up to the primitive.
The leave path includes the staged callback and its indirect PLT jump. -/
theorem wrapper_tail {X : Env Unit} {c : Core} {m : Memory} {target : Word} (w : Wrapper)
    (ready : ∀ pc ∈ w.tailPCs, PlainAt X pc) (code : Loaded m) (pc : c.core.rip = w.pc 0)
    (nonnull : c.core.read .rdi ≠ 0) (binding : w.Bound m target) :
    ∃ dest, Retires X w.tailPCs c m dest m ∧ dest.core.rip = target ∧
      dest.core.regs = c.core.regs ∧ dest.core.fsBase = c.core.fsBase ∧ dest.xmm = c.xmm :=
  Proofs.Elf.Corpus.SqliteMaurer.wrapper_tail w ready code pc nonnull binding

/-- Execute the nonnull path and commit the same lock-table update as the
Step 1 mutex operation. A contended normal lock can block at the cut. -/
theorem mutex_refines {X : Env Unit} {C : Config} {t : Nat} {r : TRec Core} {c : Core}
    {ra target : Word} (w : Wrapper) (live : C.Live (X86.mtX X))
    (present : C.th t = some r) (running : r.st = .run c)
    (ready : ∀ pc ∈ w.tailPCs, PlainAt X pc) (code : Loaded C.ms) (pc : c.core.rip = w.pc 0)
    (nonnull : c.core.read .rdi ≠ 0) (stack : stackReturn c C.ms ra)
    (binding : w.Bound C.ms target)
    (installed : X.prims.find? (·.1 == target) = some (target, w.prim.id))
    (enabled : w.enabled t (c.core.read .rdi) C.ps) :
    ∃ dest, Retires X w.tailPCs c C.ms dest C.ms ∧ dest.core.rip = target ∧
      BoundPrimitive X w.prim dest C.ms ra ∧
      MtReach (X86.mtX X) sc Prim.table MaurerSqlite.base C (resume C t r dest C.ms) ∧
      MtStep (X86.mtX X) sc Prim.table MaurerSqlite.base (resume C t r dest C.ms)
        { resume C t r (X86.primK dest ra 0) C.ms with
          ps := ⟨upd C.ps.locks (c.core.read .rdi).toNat (w.ownerAfter t)⟩ } ∧
      (X86.primK dest ra 0).core.rip = ra ∧
      (X86.primK dest ra 0).core.read .rsp = c.core.read .rsp + 8 ∧
      MaurerSqlite.mutexCall w.prim (c.core.read .rdi) =
        .prim w.prim (fun _ => [c.core.read .rdi]) (· == 0) :=
  Proofs.Elf.Corpus.SqliteMaurer.mutex_refines w live present running ready code pc nonnull stack
    binding installed enabled

end Silmaril.Elf.Corpus.SqliteMaurer
