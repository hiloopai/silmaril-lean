module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Defs

/-! # The contended arena lock of the pinned glibc `__libc_malloc`

When the inlined `lll_lock` at `0xad7dd` finds the arena word nonzero, the
`jne` at `0xad7e3` calls glibc's private wait helper; when the inlined
`lll_unlock` at `0xad7ff` reads back 2, the `jg` at `0xad806` calls the private
wake helper. Both helpers are exported `GLIBC_PRIVATE` functions of the pinned
`libc.so.6` (`nptl/lowlevellock.c`):

```
__lll_lock_wait_private (rdi = futex word):
98fc0  endbr64
98fc4  mov    eax, [rdi]
98fc6  cmp    eax, 2 ; je 98fd6       ; already contended: wait first
98fcb  mov    eax, 2                  ; retry:
98fd0  xchg   [rdi], eax              ;   word := 2, EAX := old word
98fd2  test   eax, eax ; je 99010     ;   old word 0: acquired, return
98fd6  nop ; xor r10d, r10d           ; no timeout
98fda  mov    edx, 2                  ; expected value 2
98fdf  mov    esi, 0x80               ; FUTEX_WAIT_PRIVATE
98fe4  mov    eax, 0xca ; syscall     ; futex
98feb  cmp    rax, -4096 ; jbe 98fcb  ;   success (woken, spurious): retry
98ff3  cmp    eax, -11 ; je 98fcb     ;   EAGAIN: retry
98ff8  cmp    eax, -4 ; je 98fcb      ;   EINTR: retry
98ffd  …   call __libc_fatal          ;   any other error: abort
99010  ret

__lll_lock_wake_private (rdi = futex word):
99080  endbr64 ; xor r10d, r10d
99087  mov    edx, 1                  ; wake at most one
9908c  mov    esi, 0x81               ; FUTEX_WAKE_PRIVATE
99091  mov    eax, 0xca ; syscall ; ret
```

The malloc side: `jne ada18` (`mov rdi, r12; call 98fc0; jmp ad7e9`) joins the
fast path at `0xad7e9`, and `cmp edx, 1; jg ada28` after the release exchange
calls the wake helper only when the old word was 2.

This file names those bytes and the abstract effect of the exchange of 2 on
the ghost-owned lock of `MallocArenaLock.Defs`. It says nothing about
reachability, `R12`/`RDI` holding an arena, or whole-lock properties.
-/

@[expose] public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended

open Silmaril.Elf
open Silmaril.X86 (Byte)
open Silmaril.X86.Atomic9 (Instr)
open Silmaril.X86.Ext (Mem)
open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock (LockWord Lock Represents Acquire)

/-! ## The two private helpers -/

/-- `__lll_lock_wait_private@@GLIBC_PRIVATE`. -/
def waitSelector : Sel :=
  .dyn ⟨nameOf "__lll_lock_wait_private", false,
    some ⟨nameOf "GLIBC_PRIVATE", 157536133, false⟩⟩

/-- Dynamic symbol 1114: 81 bytes at `0x98fc0`. -/
def waitEntry : Def := { index := 1114, value := 0x98fc0, size := 81, ifunc := false, abs := false }

/-- `__lll_lock_wake_private@@GLIBC_PRIVATE`. -/
def wakeSelector : Sel :=
  .dyn ⟨nameOf "__lll_lock_wake_private", false,
    some ⟨nameOf "GLIBC_PRIVATE", 157536133, false⟩⟩

/-- Dynamic symbol 1144: 25 bytes at `0x99080`. -/
def wakeEntry : Def := { index := 1144, value := 0x99080, size := 25, ifunc := false, abs := false }

/-- The whole body of the wait helper. -/
def waitBytes : List Byte :=
  [0xf3, 0x0f, 0x1e, 0xfa, 0x8b, 0x07, 0x83, 0xf8, 0x02, 0x74, 0x0b, 0xb8, 0x02, 0x00, 0x00,
   0x00, 0x87, 0x07, 0x85, 0xc0, 0x74, 0x3a, 0x90, 0x45, 0x31, 0xd2, 0xba, 0x02, 0x00, 0x00,
   0x00, 0xbe, 0x80, 0x00, 0x00, 0x00, 0xb8, 0xca, 0x00, 0x00, 0x00, 0x0f, 0x05, 0x48, 0x3d,
   0x00, 0xf0, 0xff, 0xff, 0x76, 0xd8, 0x83, 0xf8, 0xf5, 0x74, 0xd3, 0x83, 0xf8, 0xfc, 0x74,
   0xce, 0x55, 0x48, 0x8d, 0x3d, 0x13, 0x90, 0x13, 0x00, 0x48, 0x89, 0xe5, 0xe8, 0x13, 0x7b,
   0xff, 0xff, 0x0f, 0x1f, 0x00, 0xc3]

/-- The whole body of the wake helper. -/
def wakeBytes : List Byte :=
  [0xf3, 0x0f, 0x1e, 0xfa, 0x45, 0x31, 0xd2, 0xba, 0x01, 0x00, 0x00, 0x00, 0xbe, 0x81, 0x00,
   0x00, 0x00, 0xb8, 0xca, 0x00, 0x00, 0x00, 0x0f, 0x05, 0xc3]

/-! ## Named addresses -/

/-- `mov eax, 2`: the top of the retry loop. -/
def retryAddress : Nat := 0x98fcb

/-- `xchg [rdi], eax`: the exchange of 2. -/
def exchangeAddress : Nat := 0x98fd0

/-- `test eax, eax`: the test of the exchanged-out word. -/
def testAddress : Nat := 0x98fd2

/-- `nop`: the start of the wait set-up. -/
def waitSetupAddress : Nat := 0x98fd6

/-- The `syscall` of `FUTEX_WAIT_PRIVATE`. -/
def waitSyscallAddress : Nat := 0x98fe9

/-- The instruction after it: the result check. -/
def waitResultAddress : Nat := 0x98feb

/-- The only `ret` of the wait helper. -/
def waitReturnAddress : Nat := 0x99010

/-- The `syscall` of `FUTEX_WAKE_PRIVATE`. -/
def wakeSyscallAddress : Nat := 0x99096

/-- `xchg dword ptr [rdi], eax` (implicitly locked). -/
def exchangeBytes : List Byte := [0x87, 0x07]

def exchange : Instr := .new (.xchg .d (.mem (Mem.ofReg .rdi none 0)) .rax)

/-! ## The malloc side -/

/-- `jne ada18` after the inlined `lll_lock` at `0xad7dd`. -/
def lockBranchAddress : Nat := 0xad7e3

def lockBranchBytes : List Byte := [0x0f, 0x85, 0x2f, 0x02, 0x00, 0x00]

/-- The fast and the slow acquire meet here (`mov rsi, rbx` before `_int_malloc`). -/
def joinAddress : Nat := 0xad7e9

/-- `mov rdi, r12; call __lll_lock_wait_private; jmp ad7e9`. -/
def slowCallAddress : Nat := 0xada18

def slowCallBytes : List Byte :=
  [0x4c, 0x89, 0xe7, 0xe8, 0xa0, 0xb5, 0xfe, 0xff, 0xe9, 0xc4, 0xfd, 0xff, 0xff]

/-- The return address of the call to the wait helper (`jmp ad7e9`). -/
def slowReturnAddress : Nat := 0xada20

/-- `cmp edx, 1; jg ada28` after the inlined `lll_unlock` at `0xad7ff`. -/
def wakeDecisionAddress : Nat := 0xad803

def wakeDecisionBytes : List Byte := [0x83, 0xfa, 0x01, 0x0f, 0x8f, 0x1c, 0x02, 0x00, 0x00]

/-- `mov rdi, r12; mov [rbp-0x28], rax; call __lll_lock_wake_private; …`. -/
def wakeCallAddress : Nat := 0xada28

/-- The instruction after the release when no wake is needed. -/
def noWakeAddress : Nat := 0xad80c

/-! ## The 0/1/2 protocol on the ghost-owned lock

The exchange of 2 always leaves the word `contended`. If it read `unlocked`,
the exchanging thread now holds the lock; otherwise the lock is unchanged
(held by its earlier, ghost, owner) and the thread goes on to wait. -/

/-- The abstract lock after `tid` exchanges 2 into a word that read `w`. -/
def exchangeLock (tid : Nat) : LockWord → Lock → Lock
  | .unlocked, _ => .held tid
  | _, lock => lock

/-- The release wakes a waiter exactly when it read back `contended`. -/
def wakes : LockWord → Bool
  | .contended => true
  | _ => false

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Contended
