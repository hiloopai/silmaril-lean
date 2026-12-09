module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Defs
public import Silmaril.Elf.Staged.Pinned.GlibcLibc.Thms
public import Silmaril.Libc.Ptmalloc.Version.Facts
import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned.Step
import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned.Blocks

/-! # The pinned `head`, `step` and `avoid` blocks refine the IR's blocks

`*_code` checks each block's bytes against the hashed pinned file (through its program
header 3, the executable `PT_LOAD`); `*_decode` decodes them with the repository's x86
decoder (`Atomic9.decode`, which reads the `lock cmpxchg`); `step_refines`, `head_acquired`,
`head_failed`, `avoid_keep` and `avoid_skip` run the decoded instructions (`Atomic9.exec`, at
any load base `base`, against one sequential memory per block) and match the IR block: the
machine's accesses are the IR's requests with the answers the memory gave, and the machine
stops at the program point of the block the IR continues with (or at `out:`), with `rbx`
holding the IR's current arena.

* `head` (`0xaa445`, 12 bytes): `mov eax,ecx; lock cmpxchg [rbx],edx; jne step`. With
  `ecx = 0` and `edx = 1` the trylock **acquires** exactly when the dword at `rbx` is 0: it
  stores 1 and falls through to `out:` (`head_acquired`). Otherwise it **fails**: the old
  dword is written back (a locked RMW always writes), goes into `eax`, and the block jumps to
  `step` (`head_failed`). The IR's `trylock` answer is that bit; nothing else of the lock
  protocol (what 1 and 2 mean, who unlocks, futex waits) is claimed here.
* `avoid` (`0xaa57f`, 9 bytes) and its out-of-line skip (`0xaa828`, 13 bytes):
  `cmp r12,rbx; je skip` and `mov rbx,[r12+0x870]; jmp wait`. When `rbx` is not the arena to
  avoid the block goes to `wait` with no access (`avoid_keep`); otherwise it loads the avoided
  arena's `next` and goes to `wait` with it (`avoid_skip`).
* `step` (`0xaa56b`, 20 bytes): as before (`step_refines`).

The blocking `wait` block (`0xaa588`: the `lock cmpxchg` fast path and the call to
`__lll_lock_wait_private`) is **not** validated; see `Pinned.Scan.Defs.LockContract`.
The instruction-level composition of these blocks, under a memory that may change between any
two instructions, is `Pinned.Scan.Thms`.

**Proof boundary.**
* Fetch is not covered: the theorems execute decoded instructions; that the process image at
  `base + stepAddr` holds these bytes (loader, mapping, permissions) is a separate obligation,
  as in `Silmaril.Elf.Staged.Pinned.GlibcLibc.MutexUnlock`.
* `head`, `step`, `avoid` and the skip are binary-validated. `wait` is source-guided: its
  address and shape are recorded in `Pinned.Defs` from the disassembly, not proved. That this
  code is `reused_arena` at all is source-guided too (the file has no symbols for it).
* `source_guided_facts` relates the addresses to the untrusted debug-file facts
  (`facts239`); it checks agreement with those generated numbers, not that they are right.
* Each block here reads one sequential `Memory` (`Pinned.Scan.Thms` lifts this to a memory per
  instruction). The loads are single machine loads of 8 bytes. That a
  concurrent load returns a whole value some thread stored (no tearing) needs 8-byte alignment
  of `rbx + 0x870` and of `next_to_use`: `Published.aligned` provides it for arenas, and for the
  cursor it is `0x20b168 % 8 = 0` plus a page-aligned load base. The aligned-load behaviour
  itself, and which stored value a load may see, are **not** proved here under the
  `Process.Mt` x86-TSO model; they are assumptions of how the IR's answers are read.
-/

@[expose] public section

namespace Silmaril.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.Elf Silmaril.Elf.Staged.Reader Silmaril.Elf.Staged.Pinned.GlibcLibc
open Silmaril.X86 Silmaril.X86.Ext
open Silmaril.Process (Memory)

/-- The bytes at `stepAddr` are the hashed file's. -/
theorem step_code : CodeAt F stepAddr stepBytes :=
  codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3) (by decide +kernel)
    (by decide +kernel)

/-- They decode to `loadNext; cmpCursor; jneHead`, ending exactly at the block's end. -/
theorem step_decode :
    Atomic9.decode stepBytes = some (loadNext, 7) ∧
      Atomic9.decode (stepBytes.drop 7) = some (cmpCursor, 7) ∧
      Atomic9.decode (stepBytes.drop 14) = some (jneHead, 6) ∧ stepBytes.length = 20 := by
  decide +kernel

/-- **Block refinement.** From `base + stepAddr`, with the loads of `rbx->next` and of the
cursor returning `n` and `c`, the block retires to `stepPost` at the program point of the IR
block that `block av (.step, rbx)` continues with on answers `n` and `c`. -/
theorem step_refines (av : Addr) (base : Word) (s : State) (m : Memory) (n c : Word)
    (rip : s.rip = base + BitVec.ofNat 64 stepAddr)
    (hn : loadN m (s.read .rbx + 0x870#64) 8 = some n)
    (hc : loadN m (base + BitVec.ofNat 64 cursorAddr) 8 = some c) :
    ∃ p : Pc, (block av (.step, (s.read .rbx).toNat)).Runs
        [⟨.next (s.read .rbx).toNat, n.toNat⟩, ⟨.cursor, c.toNat⟩] (.inl (p, n.toNat)) ∧
      stepRun s m = .ok (stepPost s n c (base + BitVec.ofNat 64 (pcAddr p))) m :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.step_refines av base s m n c rip hn hc

/-- The bytes at `headAddr` are the hashed file's. -/
theorem head_code : CodeAt F headAddr headBytes :=
  codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3) (by decide +kernel)
    (by decide +kernel)

/-- They decode to `movAcc; cmpxchgLock; jneStep`. -/
theorem head_decode :
    Atomic9.decode headBytes = some (movAcc, 2) ∧
      Atomic9.decode (headBytes.drop 2) = some (cmpxchgLock, 4) ∧
      Atomic9.decode (headBytes.drop 6) = some (jneStep, 6) ∧ headBytes.length = 12 := by
  decide +kernel

/-- The bytes at `avoidAddr` are the hashed file's. -/
theorem avoid_code : CodeAt F avoidAddr avoidBytes :=
  codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3) (by decide +kernel)
    (by decide +kernel)

/-- They decode to `cmpAvoid; jeSkip`, ending at `wait`. -/
theorem avoid_decode :
    Atomic9.decode avoidBytes = some (cmpAvoid, 3) ∧
      Atomic9.decode (avoidBytes.drop 3) = some (jeSkip, 6) ∧ avoidBytes.length = 9 ∧
      avoidAddr + 9 = waitAddr := by
  decide +kernel

/-- The bytes at `skipAddr` are the hashed file's. -/
theorem skip_code : CodeAt F skipAddr skipBytes :=
  codeAt_of_kbytes K.wf_true K.toByteArray_eq parses (ph := ph3) (by decide +kernel)
    (by decide +kernel)

/-- They decode to `loadAvoidNext; jmpWait`. -/
theorem skip_decode :
    Atomic9.decode skipBytes = some (loadAvoidNext, 8) ∧
      Atomic9.decode (skipBytes.drop 8) = some (jmpWait, 5) ∧ skipBytes.length = 13 := by
  decide +kernel

/-- **Trylock acquired.** From `base + headAddr` with `ecx = 0`, `edx = 1`, a dword 0 at `rbx`
and a permitted store, the block stores 1 there and retires at `out:` with `eax = 0` and every
other register unchanged; the IR's `head` block, answered `true`, leaves with `acquired`. -/
theorem head_acquired (av : Addr) (base : Word) (s : State) (m m' : Memory) (w : Word)
    (rip : s.rip = base + BitVec.ofNat 64 headAddr)
    (ecx : Sz.d.read s .rcx = 0) (edx : Sz.d.read s .rdx = 1)
    (hw : loadN m (s.read .rbx) 4 = some w) (free : w.setWidth 32 = 0)
    (hs : storeN m (s.read .rbx) 4 1#64 = some m') :
    (block av (.head, (s.read .rbx).toNat)).Runs [⟨.trylock (s.read .rbx).toNat, true⟩]
        (.inr (.acquired (s.read .rbx).toNat)) ∧
      ∃ s', headRun s m = .ok s' m' ∧ s'.rip = base + BitVec.ofNat 64 outAddr ∧
        Sz.d.read s' .rax = 0 ∧ ∀ r, r ≠ .rax → s'.read r = s.read r :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.head_acquired av base s m m' w rip ecx edx hw free hs

/-- **Trylock failed.** With a nonzero dword `x` at `rbx`, the locked compare-exchange writes `x`
back, loads it into `eax`, and the block retires at `step` with every other register
unchanged; the IR's `head` block, answered `false`, continues at `step` on the same arena. -/
theorem head_failed (av : Addr) (base : Word) (s : State) (m m' : Memory) (w : Word)
    (rip : s.rip = base + BitVec.ofNat 64 headAddr) (ecx : Sz.d.read s .rcx = 0)
    (hw : loadN m (s.read .rbx) 4 = some w) (busy : w.setWidth 32 ≠ 0)
    (hs : storeN m (s.read .rbx) 4 ((w.setWidth 32).setWidth 64) = some m') :
    (block av (.head, (s.read .rbx).toNat)).Runs [⟨.trylock (s.read .rbx).toNat, false⟩]
        (.inl (.step, (s.read .rbx).toNat)) ∧
      ∃ s', headRun s m = .ok s' m' ∧ s'.rip = base + BitVec.ofNat 64 stepAddr ∧
        Sz.d.read s' .rax = w.setWidth 32 ∧ ∀ r, r ≠ .rax → s'.read r = s.read r :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.head_failed av base s m m' w rip ecx hw busy hs

/-- **Not the arena to avoid.** The block goes to `wait` on the same arena, with no access. -/
theorem avoid_keep (av : Addr) (base : Word) (s : State) (m : Memory)
    (rip : s.rip = base + BitVec.ofNat 64 avoidAddr) (r12 : (s.read .r12).toNat = av)
    (ne : s.read .rbx ≠ s.read .r12) :
    (block av (.avoid, (s.read .rbx).toNat)).Runs [] (.inl (.wait, (s.read .rbx).toNat)) ∧
      ∃ s', avoidRun s m = .ok s' m ∧ s'.rip = base + BitVec.ofNat 64 waitAddr ∧
        ∀ r, s'.read r = s.read r :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.avoid_keep av base s m rip r12 ne

/-- **Skip the arena to avoid.** The block branches to the skip, which loads the avoided arena's
`next` (from its own memory `m₂`) into `rbx` and goes to `wait`. -/
theorem avoid_skip (av : Addr) (base : Word) (s : State) (m₁ m₂ : Memory) (n : Word)
    (rip : s.rip = base + BitVec.ofNat 64 avoidAddr) (r12 : (s.read .r12).toNat = av)
    (eq : s.read .rbx = s.read .r12) (hn : loadN m₂ (s.read .r12 + 0x870#64) 8 = some n) :
    (block av (.avoid, (s.read .rbx).toNat)).Runs [⟨.next (s.read .rbx).toNat, n.toNat⟩]
        (.inl (.wait, n.toNat)) ∧
      ∃ s₁ s', avoidRun s m₁ = .ok s₁ m₁ ∧ s₁.rip = base + BitVec.ofNat 64 skipAddr ∧
        skipRun s₁ m₂ = .ok s' m₂ ∧ s'.rip = base + BitVec.ofNat 64 waitAddr ∧
        s'.read .rbx = n ∧ ∀ r, r ≠ .rbx → s'.read r = s.read r :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.avoid_skip av base s m₁ m₂ n rip r12 eq hn

/-- The machine's `next` load is the IR's footprint for `next`, when the arena's record does not
wrap the address space. -/
theorem next_footprint (a : Word) (h : a.toNat + nextOff < 2 ^ 64) :
    ((a + 0x870#64).toNat, 8) = (Req.next a.toNat).footprint cursorAddr :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.next_footprint a h

/-- The addresses agree with the generated debug-file facts (untrusted; see `Pinned.Defs`):
the block lies in `arena_get2`, the cursor is `next_to_use`, the link offset is
`malloc_state.next`, and the cursor is 8-aligned. -/
theorem source_guided_facts :
    Versions.facts239.lookup "sym:arena_get2" = some 0xaa3e0 ∧
      Versions.facts239.lookup "size:arena_get2" = some 0x4f1 ∧
      0xaa3e0 ≤ headAddr ∧ stepAddr + stepBytes.length ≤ 0xaa3e0 + 0x4f1 ∧
      skipAddr + skipBytes.length ≤ 0xaa3e0 + 0x4f1 ∧
      Versions.facts239.lookup "sym:next_to_use" = some cursorAddr ∧
      Versions.facts239.lookup "malloc_state.next" = some nextOff ∧
      Versions.facts239.lookup "sizeof:malloc_state" = some stateSize ∧
      cursorAddr % 8 = 0 := by
  decide +kernel

end Silmaril.Libc.Ptmalloc.ReusedArena.Pinned
