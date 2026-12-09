module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Defs
public import Silmaril.X86.Atomic9.Defs

/-! # The `reused_arena` scan in the pinned Ubuntu 2.39 `libc.so.6`: its blocks

The pinned file is `examples/elf/pinned/glibc-libc.so.6` (Ubuntu `libc6` 2.39-0ubuntu8.9,
SHA-256 `3a15d668…98bf`, `Silmaril.Elf.Staged.Pinned.GlibcLibc`). It is stripped: it has no
`.symtab`, and `reused_arena` (a static function) is inlined into `arena_get2` (static too),
so no symbol of the file names this code.

**Source-guided, not binary-validated:** which code is `reused_arena`. The addresses below were
located by disassembling the file and matching the C (the `next_to_use` cursor, the
`malloc_state.next` offset `0x870`, the `&main_arena` default and the `lock cmpxchg`
trylock), helped by the untrusted debug-file facts of `Silmaril.Libc.Ptmalloc.Versions.facts239`
(`arena_get2` at `0xaa3e0`, size `0x4f1`; `next_to_use` at `0x20b168`; `main_arena` at
`0x204ac0`). Those names come from `libc6-dbg` by an unchecked generator and are not believed
here; the theorems only use them as numbers.

**Binary-validated:** the bytes of the `head` (`headAddr`), `step` (`stepAddr`) and `avoid`
(`avoidAddr`) blocks and of the skip (`skipAddr`) are those of the hashed file
(`Pinned.Thms.*_code`), they decode to the instructions below (`*_decode`), and executing
them is the IR's corresponding block (`head_acquired`, `head_failed`, `step_refines`,
`avoid_keep`, `avoid_skip`; composed per instruction in `Pinned.Scan.Thms`). The `wait` block
is only recorded here (`waitAddr`), not validated.

The pinned scan (link-time addresses; `rbx` is `result`, `r12` is `avoid_arena`):

```
aa445  mov eax,ecx ; lock cmpxchg [rbx],edx ; jne aa56b     head   (trylock, ecx = 0, edx = 1)
aa451  ...                                                    out:
aa56b  mov rbx,[rbx+0x870] ; cmp rbx,[rip+0x160bef] ; jne aa445   step  (next, cursor reload)
aa57f  cmp r12,rbx ; je aa828                                 avoid
aa828  mov rbx,[r12+0x870] ; jmp aa588                        skip  (result = avoid_arena->next)
aa588  nop ; xor eax,eax ; mov edx,1 ; lock cmpxchg [rbx],edx ; je aa451 ; call __lll_lock_wait_private   wait
```
-/

@[expose] public section

namespace Silmaril.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.X86
open Silmaril.X86.Ext (Mem RM Sz Cond Base)
open Silmaril.Process (Memory)

/-- The `step` block's first byte. -/
def stepAddr : Nat := 0xaa56b

/-- The `head` block (the trylock). -/
def headAddr : Nat := 0xaa445

/-- The `avoid` block. -/
def avoidAddr : Nat := 0xaa57f

/-- The `wait` block (the blocking lock; not validated here). -/
def waitAddr : Nat := 0xaa588

/-- The out-of-line skip of `avoid_arena`, the `je` target of the `avoid` block. -/
def skipAddr : Nat := 0xaa828

/-- `out:`, where the scan leaves with a held arena. -/
def outAddr : Nat := 0xaa451

/-- `next_to_use` (link-time address). -/
def cursorAddr : Nat := 0x20b168

/-- The program point of each IR block in the pinned code. -/
def pcAddr : Pc → Nat
  | .head => headAddr
  | .step => stepAddr
  | .avoid => avoidAddr
  | .wait => waitAddr

/-- The bytes of the `step` block. -/
def stepBytes : List Byte :=
  [0x48, 0x8b, 0x9b, 0x70, 0x08, 0x00, 0x00,
   0x48, 0x3b, 0x1d, 0xef, 0x0b, 0x16, 0x00,
   0x0f, 0x85, 0xc6, 0xfe, 0xff, 0xff]

/-- `mov rbx, [rbx + 0x870]`: `result = result->next`. -/
def loadNext : Atomic9.Instr :=
  .open9 (.ext8 (.base (.load .q .rbx ⟨.reg .rbx, none, 0x870#32, fun _ => rfl⟩)))

/-- `cmp rbx, [rip + 0x160bef]`: compare with a fresh load of `next_to_use`. -/
def cmpCursor : Atomic9.Instr :=
  .open9 (.ext8 (.base (.aluR .q .cmp .rbx (.mem ⟨.rip, none, 0x160bef#32, fun _ => rfl⟩))))

/-- `jne aa445`: back to the trylock while the arena differs from the cursor. -/
def jneHead : Atomic9.Instr :=
  .open9 (.ext8 (.base (.jcc .ne 0xfffffec6#32)))

/-- The state after the `step` block: `rbx` holds the loaded link `n`, the flags are those of
`cmp n, c`, and `rip` is `pc`; every other register is unchanged. -/
def stepPost (s : State) (n c pc : Word) : State :=
  { s.write .rbx n with flags := Ext.subFlagsN n c, rip := pc }

/-- The bytes of the `head` block. -/
def headBytes : List Byte :=
  [0x89, 0xc8,
   0xf0, 0x0f, 0xb1, 0x13,
   0x0f, 0x85, 0x1a, 0x01, 0x00, 0x00]

/-- `mov eax, ecx`: the trylock's expected value (`ecx` is 0 throughout the scan). -/
def movAcc : Atomic9.Instr :=
  .open9 (.ext8 (.base (.mov .d (.reg .rax) .rcx)))

/-- `lock cmpxchg [rbx], edx`: `__libc_lock_trylock (result->mutex)`, with `edx` = 1. -/
def cmpxchgLock : Atomic9.Instr :=
  .new (.cmpxchg .d true (.mem ⟨.reg .rbx, none, 0#32, fun _ => rfl⟩) .rdx)

/-- `jne aa56b`: a failed trylock goes on to the `step` block; a successful one falls through
to `out:`. -/
def jneStep : Atomic9.Instr :=
  .open9 (.ext8 (.base (.jcc .ne 0x11a#32)))

/-- The bytes of the `avoid` block. -/
def avoidBytes : List Byte :=
  [0x49, 0x39, 0xdc,
   0x0f, 0x84, 0xa0, 0x02, 0x00, 0x00]

/-- `cmp r12, rbx`: is the arena the one to avoid? -/
def cmpAvoid : Atomic9.Instr :=
  .open9 (.ext8 (.base (.alu .q .cmp (.reg .r12) .rbx)))

/-- `je aa828`: to the skip; otherwise fall through to `wait`. -/
def jeSkip : Atomic9.Instr :=
  .open9 (.ext8 (.base (.jcc .e 0x2a0#32)))

/-- The bytes of the out-of-line skip. -/
def skipBytes : List Byte :=
  [0x49, 0x8b, 0x9c, 0x24, 0x70, 0x08, 0x00, 0x00,
   0xe9, 0x53, 0xfd, 0xff, 0xff]

/-- `mov rbx, [r12 + 0x870]`: `result = result->next` (here `result = avoid_arena`). -/
def loadAvoidNext : Atomic9.Instr :=
  .open9 (.ext8 (.base (.load .q .rbx ⟨.reg .r12, none, 0x870#32, fun _ => rfl⟩)))

/-- `jmp aa588`: to `wait`. -/
def jmpWait : Atomic9.Instr :=
  .open9 (.ext8 (.base (.jmp 0xfffffd53#32)))

/-- Run a result's state through the next instruction. -/
def andThen (r : Ext.Result) (f : State → Memory → Ext.Result) : Ext.Result :=
  match r with
  | .ok s m => f s m
  | r => r

/-- The `step` block from a state at its first instruction. -/
def stepRun (s : State) (m : Memory) : Ext.Result :=
  andThen (Atomic9.exec loadNext s m 7) fun s m =>
    andThen (Atomic9.exec cmpCursor s m 7) fun s m =>
      Atomic9.exec jneHead s m 6

/-- The `head` block from a state at its first instruction, against one memory. -/
def headRun (s : State) (m : Memory) : Ext.Result :=
  andThen (Atomic9.exec movAcc s m 2) fun s m =>
    andThen (Atomic9.exec cmpxchgLock s m 4) fun s m =>
      Atomic9.exec jneStep s m 6

/-- The `avoid` block: the comparison and the branch. -/
def avoidRun (s : State) (m : Memory) : Ext.Result :=
  andThen (Atomic9.exec cmpAvoid s m 3) fun s m => Atomic9.exec jeSkip s m 6

/-- The out-of-line skip: the load and the jump to `wait`. -/
def skipRun (s : State) (m : Memory) : Ext.Result :=
  andThen (Atomic9.exec loadAvoidNext s m 8) fun s m => Atomic9.exec jmpWait s m 5

end Silmaril.Libc.Ptmalloc.ReusedArena.Pinned
