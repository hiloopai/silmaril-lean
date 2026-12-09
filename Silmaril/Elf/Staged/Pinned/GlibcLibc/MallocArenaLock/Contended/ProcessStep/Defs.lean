module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended.Defs
public import Silmaril.Process.Mt.X86.Defs
public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.ProcessStep.Defs

/-! # Configurations and access lists of the contended-lock process steps -/

@[expose] public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended

open Silmaril.X86
open Silmaril.Process.Mt (MtCfg TRec TsoS setTh)
open Silmaril.Process.Mt.X86 (Core)

/-- `config` with thread `tid`, whose record was `thread`, running `core`;
nothing else changes. -/
def runAt {γ : Type} (config : MtCfg Core γ TsoS) (tid : Nat) (thread : TRec Core)
    (core : Core) : MtCfg Core γ TsoS :=
  { config with th := setTh config.th tid { thread with st := .run core } }

/-- An access list with no write: unknown (`none`, run as a barrier), or a
known list of reads and fences. Under TSO such a step leaves the shared
memory and every store buffer as they were. -/
def NoWrites : Option (List MemEvent.Event) → Prop
  | none => True
  | some events => ∀ event ∈ events, event.kind.writes = false

/-- At the plain instruction sites `sites` (file addresses, mapped at those
addresses), the environment installs no primitive and no library contract, and
its access lists name no write. These are the premises the plain steps of a
path need from `env`; they hold for an environment that runs the listing as
it is. -/
def Plain {γ : Type} (env : Silmaril.Process.Mt.X86.Env γ) (memory : Silmaril.Process.Memory)
    (sites : List Nat) : Prop :=
  ∀ core : Core, core.core.rip.toNat ∈ sites →
    env.prims.find? (·.1 == core.core.rip) = none ∧
      env.libs.find? (·.1 == core.core.rip) = none ∧ NoWrites (env.acc core memory)

/-- `-EINTR`, as `futex` returns it in RAX. The process model's futex arms
never return it (it has no signals); the helper's check is covered anyway. -/
def errIntr : Word := 0 - 4

/-- The plain instruction sites of the wait helper that the theorems step
through (every instruction of the helper but the exchange, the `syscall` and
the `__libc_fatal` call path). -/
def waitPlainSites : List Nat :=
  [0x98fc0, 0x98fc4, 0x98fc6, 0x98fc9, 0x98fcb, 0x98fd2, 0x98fd4, 0x98fd6, 0x98fd7, 0x98fda,
    0x98fdf, 0x98fe4, 0x98feb, 0x98ff1, 0x98ff3, 0x98ff6, 0x98ff8, 0x98ffb, 0x99010]

/-- The plain instruction sites of the wake helper before its `syscall`. -/
def wakePlainSites : List Nat := [0x99080, 0x99084, 0x99087, 0x9908c, 0x99091]

/-- The plain sites on the malloc side: the fast path's `jne`, the release's
`cmp edx, 1; jg`, the `mov rdi, r12` before the call of the wait helper, and
the `jmp` back to the join after it returns. -/
def mallocPlainSites : List Nat := [0xad7e3, 0xad803, 0xad806, 0xada18, 0xada20]

/-- The core after the exchange of 2 reads the word `w`: its value in RAX
(zero-extended from EAX), RIP past the two bytes. -/
def exchanged (core : Core) (w : MallocArenaLock.LockWord) : Core :=
  ⟨{ core.core.write .rax (BitVec.ofNat 64 w.val) with rip := core.core.rip + 2 }, core.xmm⟩

/-- The core after the fast path's `lock cmpxchg [r12], edx` (EAX 0) fails on
a word `w` that is not `unlocked`: EAX (zero-extended) is `w`, the flags are
those of `cmp 0, w` (ZF clear), RIP past the six bytes. -/
def failedAcquire (core : Core) (w : MallocArenaLock.LockWord) : Core :=
  ⟨{ core.core.write .rax (BitVec.ofNat 64 w.val) with
      flags := Ext.subFlagsN (0#32) (BitVec.ofNat 32 w.val), rip := core.core.rip + 6 },
    core.xmm⟩

/-- `config` with thread `tid`, whose record was `thread`, blocked in
`FUTEX_WAIT` on `address`, to resume as `resume`. -/
def waitAt {γ : Type} (config : MtCfg Core γ TsoS) (tid : Nat) (thread : TRec Core)
    (address : Nat) (resume : Word → Core) : MtCfg Core γ TsoS :=
  { config with th := setTh config.th tid { thread with st := .wait address resume } }

/-- A `syscall` resumption of a thread whose core was `core`: the result in
RAX, RIP `after`, RDI and the XMM file kept. -/
def ResumesAt (core : Core) (after : Word) (resume : Word → Core) : Prop :=
  ∀ result : Word, (resume result).core.rip = after ∧ (resume result).core.read .rax = result ∧
    (resume result).core.read .rdi = core.core.read .rdi ∧ (resume result).xmm = core.xmm

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended
