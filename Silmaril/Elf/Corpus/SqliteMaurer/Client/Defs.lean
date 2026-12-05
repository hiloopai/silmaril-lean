module

public import Silmaril.Elf.Corpus.SqliteMaurer.Defs

/-!
The caller is a synthetic SysV harness for the partial two-byte connection
model. It starts each thread in the pinned enter wrapper with three prepared
return slots. The guard compares the connection tag to one and skips the
engine on a closed connection. A closed path skips the unused return slot.
The mutex and engine addresses are already bound at the process cut.
-/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteMaurer.Client

open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.X86 (Core Env LibFn)
open Silmaril.X86 (Word)
open Silmaril.X86.Ext (loadN)

def code : Silmaril.X86.Decompile.Region := ⟨0x200000, [
  0x80, 0x7d, 0x00, 0x01,       -- cmp byte ptr [rbp], 1
  0x75, 0x05,                   -- jne closed
  0xe9, 0xf5, 0x01, 0x00, 0x00, -- jmp engine
  0x48, 0x83, 0xc4, 0x08,       -- closed: add rsp, 8
  0x48, 0x89, 0xdf,             -- prepare: mov rdi, rbx
  0xe9, 0x59, 0xff, 0xe0, 0xff, -- jmp sqlite3_mutex_leave
  0xeb, 0xfe]⟩                  -- idle: jmp idle

def lockTarget : Word := 0x200100
def unlockTarget : Word := 0x200110
def bodyTarget : Word := 0x200200

def guardPC : Word := 0x200000
def preparePC : Word := 0x20000f
def idlePC : Word := 0x200017

def dbBytes (p : MaurerSqlite.Layout) (w : Nat) : Prop :=
  ∃ a ∈ MaurerSqlite.dbFootprint, p.address a = w

/-- The engine cut has the exact Step 1 effect and returns with the SysV
callee-saved registers, TLS base, and stack discipline specified by PrimRet. -/
def engine (p : MaurerSqlite.Layout) : LibFn Unit :=
  fun t c m _ out =>
    ∃ ra c' m' reply, stackReturn c m ra ∧ X86.PrimRet c.core ra (c'.core.read .rax) c' ∧
      m.WritesWithin m' (dbBytes p) ∧
      MaurerSqlite.dbBody.post t (fun _ => 0) (fun a => p.bytes m a.val) ()
        (fun a => p.bytes m' a.val) () reply ∧ out = some (c', m', ())

/-- CSL counts any shared footprint overlap, including two simultaneous reads.
The list reports the mutable shared guard byte. Instruction fetch and the
immutable callback, GOT and prepared return words are validated by the image
invariant. No client instruction writes a byte. -/
def env (p : MaurerSqlite.Layout) : Env Unit where
  prims := [(lockTarget, Prim.Std.mutexLock.id), (unlockTarget, Prim.Std.mutexUnlock.id)]
  libs := [(bodyTarget, engine p)]
  acc c _ := some (if c.core.rip = guardPC then [MaurerSqlite.lifecycle.event p .load] else [])

inductive Site where
  | enterTest | enterBranch | enterJump | lock
  | guard | branch (openDb : Bool) | jumpBody | skipBody | body
  | prepare | jumpLeave | leaveTest | leaveBranch | leaveJump | callback | plt | unlock | idle
  deriving DecidableEq

def Site.rip : Site → Word
  | .enterTest => 0xff50 | .enterBranch => 0xff53 | .enterJump => 0xff55 | .lock => lockTarget
  | .guard => guardPC | .branch _ => 0x200004 | .jumpBody => 0x200006 | .skipBody => 0x20000b
  | .body => bodyTarget | .prepare => preparePC | .jumpLeave => 0x200012
  | .leaveTest => 0xff70 | .leaveBranch => 0xff73 | .leaveJump => 0xff75
  | .callback => SqliteMutex.Unlock.callbackAddress | .plt => SqliteMutex.Unlock.pltAddress
  | .unlock => unlockTarget | .idle => idlePC

def Site.phase : Site → MaurerSqlite.Phase
  | .enterTest | .enterBranch | .enterJump | .lock => .enter
  | .guard => .guard
  | .branch true | .jumpBody | .body => .body
  | .branch false | .skipBody | .prepare | .jumpLeave | .leaveTest | .leaveBranch | .leaveJump
  | .callback | .plt | .unlock => .leave
  | .idle => .idle

def Site.spOffset : Site → Word
  | .enterTest | .enterBranch | .enterJump | .lock => 0
  | .guard | .branch _ | .jumpBody | .skipBody | .body => 8
  | .idle => 24
  | _ => 16

def Site.usesArg : Site → Prop
  | .enterTest | .enterBranch | .enterJump | .lock | .jumpLeave | .leaveTest | .leaveBranch
  | .leaveJump | .callback | .plt | .unlock => True
  | _ => False

def Site.zf : Site → Option Bool
  | .enterBranch | .leaveBranch => some false
  | .branch value => some value
  | _ => none

structure At (p : MaurerSqlite.Layout) (locks : MaurerSqlite.Mutexes)
    (sp : Word) (site : Site) (c : Core) : Prop where
  rip : c.core.rip = site.rip
  rsp : c.core.read .rsp = sp + site.spOffset
  db : c.core.read .rbp = BitVec.ofNat 64 (p.address MaurerSqlite.lifecycle.start)
  mutex : c.core.read .rbx = locks.dbMutex
  arg : site.usesArg → c.core.read .rdi = locks.dbMutex
  flags : ∀ b, site.zf = some b → c.core.flags.zero = some b

/-- Stacks are prepared at entry. Bounds and separation are part of the call
harness, so the synthetic connection footprint cannot alias a return word. -/
def stack (m : Memory) (sp : Word) : Prop :=
  m.readBytes sp.toNat 24 =
    some (Silmaril.Machine.LittleEndian.encodeWords [guardPC, preparePC, idlePC])

def covers (r : Silmaril.X86.Decompile.Region) (w : Nat) : Prop :=
  r.base ≤ w ∧ w < r.base + r.bytes.length

def frozen (p : MaurerSqlite.Layout) (sp : Nat → Word) (n w : Nat) : Prop :=
  MaurerSqlite.configAddresses p w ∨ covers SqliteStateOps.sharedCacheRegion w ∨
    covers SqliteStateOps.mutexEnterRegion w ∨ covers SqliteMutex.region w ∨
    covers ⟨SqliteMutex.Unlock.callbackAddress.toNat, SqliteMutex.Unlock.callbackBytes⟩ w ∨
    covers ⟨SqliteMutex.Unlock.pltAddress.toNat, SqliteMutex.Unlock.pltBytes⟩ w ∨
    covers code w ∨
    (SqliteMutex.Unlock.jumpSlot.off ≤ w ∧ w < SqliteMutex.Unlock.jumpSlot.off + 8) ∨
    ∃ t < n, (sp t).toNat ≤ w ∧ w < (sp t).toNat + 24

structure Image (p : MaurerSqlite.Layout) (sp : Nat → Word) (n : Nat) (m : Memory) : Prop where
  pinned : p.base .config = SqliteStateOps.configBase
  configMapped : (m.readBytes SqliteStateOps.configBase SqliteStateOps.configSize).isSome
  sqlite : Loaded m
  caller : code.LoadedIn m
  lock : Wrapper.Bound .enter m lockTarget
  unlock : Wrapper.Bound .leave m unlockTarget
  stackWords : ∀ t < n, stack m (sp t)
  separateStacks : ∀ t < n, ∀ u < n, t ≠ u →
    (sp t).toNat + 24 ≤ (sp u).toNat ∨ (sp u).toNat + 24 ≤ (sp t).toNat
  separateDb : ∀ w, dbBytes p w → ¬ frozen p sp n w
  connection : MaurerSqlite.InitialMemory p m

def initialCore (p : MaurerSqlite.Layout) (locks : MaurerSqlite.Mutexes) (sp : Word) : Core :=
  ⟨⟨fun r => match r with
      | .rsp => sp | .rbp => BitVec.ofNat 64 (p.address MaurerSqlite.lifecycle.start)
      | .rdi | .rbx => locks.dbMutex | _ => 0,
    Site.enterTest.rip, ⟨none, none, none, none, none, none⟩, 0⟩, fun _ => 0⟩

def initial (p : MaurerSqlite.Layout) (locks : MaurerSqlite.Mutexes)
    (sp : Nat → Word) (n : Nat) (m : Memory) : Config where
  th t := if t < n then some ⟨.run (initialCore p locks (sp t)), none⟩ else none
  ms := m
  ps := {}
  g := ()
  mt := decide (1 < n)
  status := none

def criticalPCs : List Word :=
  [Site.guard.rip, (Site.branch true).rip, Site.jumpBody.rip, Site.skipBody.rip,
    Site.body.rip, Site.prepare.rip, Site.jumpLeave.rip, Site.leaveTest.rip,
    Site.leaveBranch.rip, Site.leaveJump.rip, Site.callback.rip, Site.plt.rip, Site.unlock.rip]

def Critical (C : Config) (t : Nat) : Prop :=
  ∃ c, C.th t = some ⟨.run c, none⟩ ∧ c.core.rip ∈ criticalPCs

/-- Per-thread projection onto the Step 1 control state. Wrapper and PLT
instructions stutter. The comparison, the engine callout, and the two mutex
primitives advance the abstract machine. -/
structure Related (p : MaurerSqlite.Layout) (locks : MaurerSqlite.Mutexes)
    (sp : Nat → Word) (n : Nat) (C : Config) (A : MaurerSqlite.Config) : Prop where
  memory : A.ms = C.ms
  lockTable : A.ps = C.ps
  status : A.status = C.status
  present : ∀ t < n, ∃ site c regs, C.th t = some ⟨.run c, none⟩ ∧
    A.th t = some (MaurerSqlite.recordAt p locks (site.phase, regs)) ∧ At p locks (sp t) site c
  absent : ∀ t, n ≤ t → C.th t = none ∧ A.th t = none

end Silmaril.Elf.Corpus.SqliteMaurer.Client
