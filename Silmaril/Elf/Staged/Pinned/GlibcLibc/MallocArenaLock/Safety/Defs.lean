module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol.Defs
public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.ProcessStep.Defs

/-! # From TSO process configurations to the arena-lock protocol

This file relates a configuration `C` of the multithreaded x86-64 process
`MtProc env tso` to a state `s` of the abstract protocol (`Protocol.Defs`)
for the arena lock word at address `a`.

## Lock sites

A running thread is *at a lock site of `a`* when its core is at one of the
five instructions where the protocol acts, with the register values the
preceding instructions set and the word address `a`:

| Site | RIP | Registers | Protocol steps |
| --- | --- | --- | --- |
| `AtAcquire` | `0xad7dd` | EAX 0, EDX 1, R12 = `a` | `fastAcquire` / `fastFail` |
| `AtExchange` | `0x98fd0` | EAX 2, RDI = `a` | `exchange` |
| `AtRelease` | `0xad7ff` | EDX 0, R12 = `a` | `release` |
| `AtWait` | `0x98fe9` | `futex(a, FUTEX_WAIT_PRIVATE, 2)` | `block` / `again` |
| `AtWake` | `0x99096` | `futex(a, FUTEX_WAKE_PRIVATE, 1)` | `wake` |

## The abstraction (`Abs`)

* **word:** the shared memory holds `s.word` at `a`;
* **pending:** no thread's store buffer holds a pending store that overlaps
  the word (`NoPending`) — under TSO, any such store would change the word
  later without a lock instruction;
* **threads:** every thread's record agrees with its ghost phase (`Agrees`):
  an absent thread is `out`; a thread at a lock site has that site's phase
  (`SitePhase`); a thread blocked on `a` is exactly a `blocked` one, and
  resumes at `0x98feb`, the wait helper's result check.

The phases of threads *between* sites are ghost: nothing here reads them off
the program counter. They change only at the modeled steps below, or by the
three ghost moves `begin`, `peek`, `resume` (`Edge`) that a client's step may
make (`Moves`).

## Premises (`Ready`, `SiteEnv`, `Frame`)

* `Ready a C`: every thread's view of memory has the pinned code at its
  link-time addresses, and the word is writable — *correct arena
  initialization* (and that nothing has overwritten the code) is assumed per
  configuration, not proved;
* `SiteEnv env`: at the five site addresses the environment installs no
  primitive or library contract, and the access lists it gives the three
  locked instructions are barriers (as the decoded lists are);
* `Frame env P base a C s`, **the client/frame premise**: every process step
  from `C` that is not one of those this file models (a store-buffer flush, a
  spurious wake-up of a waiter on `a`, or a step that moves a thread at a lock
  site) is `Quiet`: it leaves the word's bytes as they were, leaves no
  pending store to the word in any buffer, and admits a ghost update by
  `begin`/`peek`/`resume` moves after which `Agrees` holds again. This is
  where the assumptions *no unmodeled writes to the word*, *release only by
  the current owner* (a thread that reaches `AtRelease` is `held`) and *no
  other `FUTEX_WAIT` on the word* live. It does not assume mutual exclusion,
  the invariant, or anything about which waiter a wake picks.
-/

@[expose] public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock (LockWord)
open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol
open Silmaril.Process (Memory)
open Silmaril.Process.Mt (MtCfg TRec TsoS BufEntry PrimTable Base setTh tso)
open Silmaril.Process.Mt.X86 (Env Core MtProc)
open Silmaril.X86 (Word)
open Silmaril.X86.Ext (Loaded)

/-! ## Lock sites -/

/-- At the inlined `lock cmpxchg [r12], edx` with EAX 0, EDX 1, on the word `a`. -/
def AtAcquire (a : Nat) (c : Core) : Prop :=
  c.core.rip = 0xad7dd ∧ c.core.read .rax = 0 ∧ c.core.read .rdx = 1 ∧ (c.core.read .r12).toNat = a

/-- At the wait helper's `xchg [rdi], eax` with EAX 2, on the word `a`. -/
def AtExchange (a : Nat) (c : Core) : Prop :=
  c.core.rip = 0x98fd0 ∧ c.core.read .rax = 2 ∧ (c.core.read .rdi).toNat = a

/-- At the inlined `xchg [r12], edx` with EDX 0, on the word `a`. -/
def AtRelease (a : Nat) (c : Core) : Prop :=
  c.core.rip = 0xad7ff ∧ c.core.read .rdx = 0 ∧ (c.core.read .r12).toNat = a

/-- At the wait helper's `syscall`: `futex(a, FUTEX_WAIT_PRIVATE, 2, …)`. -/
def AtWait (a : Nat) (c : Core) : Prop :=
  c.core.rip = 0x98fe9 ∧ c.core.read .rax = 0xca ∧ c.core.read .rsi = 0x80 ∧
    c.core.read .rdx = 2 ∧ (c.core.read .rdi).toNat = a

/-- At the wake helper's `syscall`: `futex(a, FUTEX_WAKE_PRIVATE, 1, …)`. -/
def AtWake (a : Nat) (c : Core) : Prop :=
  c.core.rip = 0x99096 ∧ c.core.read .rax = 0xca ∧ c.core.read .rsi = 0x81 ∧
    c.core.read .rdx = 1 ∧ (c.core.read .rdi).toNat = a

def AtSite (a : Nat) (c : Core) : Prop :=
  AtAcquire a c ∨ AtExchange a c ∨ AtRelease a c ∨ AtWait a c ∨ AtWake a c

/-- The five site addresses. -/
def SiteRip (rip : Word) : Prop :=
  rip = 0xad7dd ∨ rip = 0x98fd0 ∨ rip = 0xad7ff ∨ rip = 0x98fe9 ∨ rip = 0x99096

/-- The three locked instructions' addresses. -/
def LockedRip (rip : Word) : Prop := rip = 0xad7dd ∨ rip = 0x98fd0 ∨ rip = 0xad7ff

/-- A thread at a lock site is in that site's phase. -/
def SitePhase (a : Nat) (c : Core) (p : Phase) : Prop :=
  (AtAcquire a c → p = .fast) ∧ (AtExchange a c → p = .slow) ∧ (AtRelease a c → p = .held) ∧
    (AtWait a c → p = .waiting) ∧ (AtWake a c → p = .waking)

/-- The wait helper's result check, where a `FUTEX_WAIT` resumes. -/
def waitResume : Word := 0x98feb

/-- A thread record agrees with a ghost phase. -/
def Agrees (a : Nat) : Option (TRec Core) → Phase → Prop
  | none, p => p = .out
  | some r, p =>
    match r.st with
    | .run c => p ≠ .blocked ∧ SitePhase a c p
    | .wait b k => (b = a → p = .blocked ∧ ∀ w, (k w).core.rip = waitResume) ∧ (b ≠ a → p ≠ .blocked)
    | .exited => p ≠ .blocked

/-! ## The abstraction -/

/-- A pending store that does not overlap the dword at `a`. -/
def Apart (a : Nat) (e : BufEntry) : Prop := e.1 + e.2.length ≤ a ∨ a + 4 ≤ e.1

/-- No store buffer holds a pending store to the word at `a`. -/
def NoPending (a : Nat) (ms : TsoS) : Prop := ∀ t, ∀ e ∈ ms.buf t, Apart a e

/-- **The abstraction** of a TSO configuration as a protocol state for the word at `a`. -/
structure Abs {γ : Type} (a : Nat) (C : MtCfg Core γ TsoS) (s : St) : Prop where
  word : C.ms.mem.readBytes a 4 = some s.word.bytes
  pending : NoPending a C.ms
  threads : ∀ t, Agrees a (C.th t) (s.phase t)

/-! ## Premises -/

/-- The pinned code at its link-time addresses. -/
def Code (memory : Memory) : Prop :=
  Loaded memory 0xad7dd acquireBytes ∧ Loaded memory 0xad7ff releaseBytes ∧
    Loaded memory 0x98fc0 Contended.waitBytes ∧ Loaded memory 0x99080 Contended.wakeBytes

/-- Per configuration: every thread sees the pinned code, and the word is
writable (assumed: correct initialization and no code modification). -/
structure Ready {γ : Type} (a : Nat) (C : MtCfg Core γ TsoS) : Prop where
  code : ∀ t, Code (tso.view C.ms t)
  writable : C.ms.mem.Permitted .write a 4

/-- The environment runs the five sites as the listing says. -/
structure SiteEnv {γ : Type} (env : Env γ) : Prop where
  noPrim : ∀ c : Core, SiteRip c.core.rip → env.prims.find? (·.1 == c.core.rip) = none
  noLib : ∀ c : Core, SiteRip c.core.rip → env.libs.find? (·.1 == c.core.rip) = none
  locked : ∀ (c : Core) (m : Memory) es, LockedRip c.core.rip → env.acc c m = some es →
    Silmaril.Process.Mt.barrier es = true

/-- The ghost moves a client step may make: `begin`, `peek`, `resume`. -/
def Edge : Phase → Phase → Prop
  | .out, .fast => True
  | .slow, .waiting => True
  | .blocked, .slow => True
  | _, _ => False

/-- Finitely many threads take ghost moves; every other phase is kept. -/
def Moves (phase phase' : Nat → Phase) : Prop :=
  ∃ ts : List Nat, (∀ t, t ∉ ts → phase' t = phase t) ∧
    ∀ t ∈ ts, phase' t = phase t ∨ Edge (phase t) (phase' t)

/-- A step that leaves the lock alone. -/
def Quiet {γ : Type} (a : Nat) (C C' : MtCfg Core γ TsoS) (s : St) : Prop :=
  C'.ms.mem.readBytes a 4 = C.ms.mem.readBytes a 4 ∧ NoPending a C'.ms ∧
    ∃ phase', Moves s.phase phase' ∧ ∀ t, Agrees a (C'.th t) (phase' t)

/-- A running thread at a lock site of `a`. -/
def SiteThread {γ : Type} (a : Nat) (C : MtCfg Core γ TsoS) (u : Nat) : Prop :=
  ∃ r c, C.th u = some r ∧ r.st = .run c ∧ AtSite a c

/-- `C'` is `C` after a store-buffer flush. -/
def Flush {γ : Type} (C C' : MtCfg Core γ TsoS) : Prop :=
  ∃ ms', tso.silent C.ms ms' ∧ C' = { C with ms := ms' }

/-- `C'` is `C` after a spurious wake-up of a waiter on `a`. -/
def SpuriousOn {γ : Type} (a : Nat) (C C' : MtCfg Core γ TsoS) : Prop :=
  ∃ u r k, C.th u = some r ∧ r.st = .wait a k ∧
    C' = { C with th := setTh C.th u { r with st := .run (k 0) } }

/-- **The client/frame premise** at `C`: every process step that is not a
flush, not a spurious wake-up on `a`, and moves no thread at a lock site of
`a`, is `Quiet`. -/
def Frame {γ : Type} (env : Env γ) (P : PrimTable γ) (base : Base γ) (a : Nat)
    (C : MtCfg Core γ TsoS) (s : St) : Prop :=
  ∀ C', MtProc env tso P base C C' → ¬ Flush C C' → ¬ SpuriousOn a C C' →
    (∀ u, SiteThread a C u → C'.th u = C.th u) → Quiet a C C' s

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Safety
