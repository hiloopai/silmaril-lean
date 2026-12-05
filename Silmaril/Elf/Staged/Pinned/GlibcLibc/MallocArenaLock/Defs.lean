module

public import Silmaril.Elf.Facts.Defs
public import Silmaril.X86.MemEvent.Defs

/-! # The arena lock sites of the pinned glibc `__libc_malloc`

File addresses are link-time virtual addresses in the pinned Ubuntu glibc
2.39-0ubuntu8.9 `libc.so.6` (x86-64 Linux). The multithreaded path of
`__libc_malloc` (`malloc/malloc.c`) takes the thread's arena with
`arena_get`, so `__libc_lock_lock (ar_ptr->mutex)`, calls `_int_malloc`, and
releases with `__libc_lock_unlock (ar_ptr->mutex)`. Both lock macros are
glibc's private low-level lock (`sysdeps/nptl/lowlevellock.h`), inlined here:

```
ad7c2  mov    rax, [rip+…]        ; TLS offset of thread_arena
ad7c9  mov    r12, fs:[rax]       ; ar_ptr = thread_arena
ad7cd  test   r12, r12 ; je …     ; no arena yet (initialization path)
ad7d6  xor    eax, eax
ad7d8  mov    edx, 1
ad7dd  lock cmpxchg [r12], edx    ; lll_lock: 0 → 1
ad7e3  jne    ada18               ;   contended: __lll_lock_wait_private
…
ad7ef  call   _int_malloc
…
ad7fd  xor    edx, edx
ad7ff  xchg   [r12], edx          ; lll_unlock: old word into EDX, 0 stored
ad803  cmp    edx, 1
ad806  jg     ada28               ;   old word 2: __lll_lock_wake_private
```

`mutex` is the first field of `struct malloc_state`, so the lock word is the
dword at `ar_ptr` itself. This file names the two sites and the abstract
state of one arena lock. It does not establish that a run reaches either site,
that `R12` holds an arena, or anything about the slow paths.
-/

@[expose] public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock

open Silmaril.Elf
open Silmaril.X86 (Byte)
open Silmaril.X86.Atomic9 (Instr)
open Silmaril.X86.Ext (Mem)

/-! ## The pinned symbol and the two sites -/

/-- The default version of `__libc_malloc`. -/
def selector : Sel :=
  .dyn ⟨nameOf "__libc_malloc", false, some ⟨nameOf "GLIBC_2.2.5", 157882997, false⟩⟩

/-- Dynamic symbol 2479: `__libc_malloc@@GLIBC_2.2.5`, 796 bytes at `0xad750`. -/
def entry : Def := { index := 2479, value := 0xad750, size := 796, ifunc := false, abs := false }

/-- The inlined `lll_lock` fast path. -/
def acquireAddress : Nat := 0xad7dd

/-- `lock cmpxchg dword ptr [r12], edx`. -/
def acquireBytes : List Byte := [0xf0, 0x41, 0x0f, 0xb1, 0x14, 0x24]

def acquire : Instr := .new (.cmpxchg .d true (.mem (Mem.ofReg .r12 none 0)) .rdx)

/-- The inlined `lll_unlock` after `_int_malloc` returns a chunk. -/
def releaseAddress : Nat := 0xad7ff

/-- `xchg dword ptr [r12], edx` (implicitly locked). -/
def releaseBytes : List Byte := [0x41, 0x87, 0x14, 0x24]

def release : Instr := .new (.xchg .d (.mem (Mem.ofReg .r12 none 0)) .rdx)

/-! ## The lock word and the abstract lock

glibc's private low-level lock keeps one dword: 0 is unlocked, 1 is locked
with no recorded waiter, 2 is locked with possible waiters. The word names no
owner, so the owner below is ghost state. -/

/-- The three values of a low-level lock word. -/
inductive LockWord where
  | unlocked
  | locked
  | contended
  deriving DecidableEq, Repr

/-- The numeric value of a lock word. -/
def LockWord.val : LockWord → Nat
  | .unlocked => 0
  | .locked => 1
  | .contended => 2

/-- The little-endian dword of a lock word. -/
def LockWord.bytes (w : LockWord) : List Byte := [BitVec.ofNat 8 w.val, 0, 0, 0]

/-- One arena lock: free, or held by a thread. -/
inductive Lock where
  | free
  | held (tid : Nat)
  deriving DecidableEq, Repr

/-- The word represents the abstract lock: a free lock is `unlocked`; a held
lock is `locked` or `contended`. -/
def Represents : LockWord → Lock → Prop
  | .unlocked, .free => True
  | .locked, .held _ => True
  | .contended, .held _ => True
  | _, _ => False

/-- The abstract acquire: a free lock becomes held by `tid`. -/
inductive Acquire (tid : Nat) : Lock → Lock → Prop where
  | free : Acquire tid .free (.held tid)

/-- The abstract release: a lock held by `tid` becomes free. -/
inductive Release (tid : Nat) : Lock → Lock → Prop where
  | held : Release tid (.held tid) .free

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock
