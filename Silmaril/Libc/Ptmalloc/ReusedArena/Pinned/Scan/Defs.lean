module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Defs

/-! # The pinned scan, one decoded instruction at a time, under a changing memory

The pinned blocks `head`, `step` and `avoid` (with its out-of-line skip) are ten decoded
instructions (`scanCode`). `Step` runs one of them against a memory that the environment chooses
for that instruction alone, and `Steps` chains such steps. Nothing relates the memory one
instruction sees to the memory the previous one saw or wrote: other threads (publication by
`_int_new_arena`, other scanners moving `next_to_use`, lock and unlock of any arena) may run
between any two instructions, including between the `step` block's `next` load and its cursor
reload. No snapshot of the list or of the cursor is assumed.

`emits` reads off the IR accesses an instruction makes and the answers that its memory gives:
the trylock's answer is whether the dword at `rbx` was 0 (the `lock cmpxchg` expects 0), a
`next` answer is the loaded link, a cursor answer is the loaded `next_to_use`.

`Corr` relates a machine state to an IR state at a block entry. `ecx = 0` and `edx = 1` are the
trylock's expected and new values; they are set before the scan (`mov edx,1` at `aa440`) and no
scan instruction writes them, so `Corr` keeps them. That they hold on entry is a premise.

**Outside this model.**
* Fetch: `scanCode` is the decode of the file's bytes (`Pinned.Scan.Thms.code_pinned`), but that the
  process image at `base + off` holds those bytes (loader, mapping, permissions) is not proved.
* Each instruction reads one sequential memory: an 8-byte aligned plain load returns a whole
  value (no tearing), and the `lock cmpxchg` is one atomic read-modify-write. Which stored value
  a load may return under x86-TSO, and that it is a published arena (`LiveEnv`), are separate
  premises, not consequences of `Process.Mt`.
* `wait` (the blocking `__libc_lock_lock`, with its call to `__lll_lock_wait_private`) has no
  instructions here; `LockContract` names what the IR's `lock` request assumes of it.
* The entry (the first cursor load and its `&main_arena` default) and `out:`.
-/

@[expose] public section

namespace Silmaril.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.X86
open Silmaril.X86.Ext (Sz loadN)
open Silmaril.Process (Memory)

/-- The decoded instructions of the pinned `head`, `step` and `avoid` blocks and of the skip,
by link-time address, with their lengths. `wait` and `out:` have none. -/
def scanCode : Nat → Option (Atomic9.Instr × Nat)
  | 0xaa445 => some (movAcc, 2)
  | 0xaa447 => some (cmpxchgLock, 4)
  | 0xaa44b => some (jneStep, 6)
  | 0xaa56b => some (loadNext, 7)
  | 0xaa572 => some (cmpCursor, 7)
  | 0xaa579 => some (jneHead, 6)
  | 0xaa57f => some (cmpAvoid, 3)
  | 0xaa582 => some (jeSkip, 6)
  | 0xaa828 => some (loadAvoidNext, 8)
  | 0xaa830 => some (jmpWait, 5)
  | _ => none

/-- The IR accesses made by the instruction at link-time address `off`, run from `s` against
memory `m`, with the answers `m` gives. Instructions without a shared access emit nothing. -/
def emits (base : Word) (s : State) (m : Memory) (off : Nat) : List Ev :=
  if off = 0xaa447 then
    match loadN m (s.read .rbx) 4 with
    | some w => [⟨.trylock (s.read .rbx).toNat, w.setWidth 32 == 0⟩]
    | none => []
  else if off = 0xaa56b then
    match loadN m (s.read .rbx + 0x870#64) 8 with
    | some n => [⟨.next (s.read .rbx).toNat, n.toNat⟩]
    | none => []
  else if off = 0xaa572 then
    match loadN m (base + BitVec.ofNat 64 cursorAddr) 8 with
    | some c => [⟨.cursor, c.toNat⟩]
    | none => []
  else if off = 0xaa828 then
    match loadN m (s.read .r12 + 0x870#64) 8 with
    | some n => [⟨.next (s.read .r12).toNat, n.toNat⟩]
    | none => []
  else []

/-- One decoded pinned instruction, loaded at `base`, retires from `s` to `s'` against a memory
`m` of the environment's choosing; `es` are its IR accesses. -/
inductive Step (base : Word) : State → List Ev → State → Prop where
  | mk {off len : Nat} {i : Atomic9.Instr} {s s' : State} {m m' : Memory} :
      s.rip = base + BitVec.ofNat 64 off → scanCode off = some (i, len) →
      Atomic9.exec i s m len = .ok s' m' → Step base s (emits base s m off) s'

/-- A chain of `Step`s, each against its own memory. -/
inductive Steps (base : Word) : State → List Ev → State → Prop where
  | refl (s : State) : Steps base s [] s
  | tail {s t u : State} {es es' : List Ev} :
      Steps base s es t → Step base t es' u → Steps base s (es ++ es') u

/-- `s` is at the entry of the IR state `(p, a)`, scanning with `av` as the arena to avoid. -/
structure Corr (base : Word) (av : Addr) (st : St) (s : State) : Prop where
  rip : s.rip = base + BitVec.ofNat 64 (pcAddr st.1)
  rbx : (s.read .rbx).toNat = st.2
  r12 : (s.read .r12).toNat = av
  ecx : Sz.d.read s .rcx = 0
  edx : Sz.d.read s .rdx = 1

/-- **Named contract (not proved here) for the blocking lock.** `Lock s s'` is whatever the code
at `wait` does from `s` until it reaches `out:` in `s'` (`__libc_lock_lock (result->mutex)`: a
`lock cmpxchg` fast path and, when contended, `__lll_lock_wait_private`). The contract asks only
that it returns to `out:` with `rbx` unchanged. That it returns at all, and that the thread then
holds the mutex, are the lock protocol's obligations, which this development does not discharge. -/
def LockContract (base : Word) (Lock : State → State → Prop) : Prop :=
  ∀ s s', s.rip = base + BitVec.ofNat 64 waitAddr → Lock s s' →
    s'.rip = base + BitVec.ofNat 64 outAddr ∧ s'.read .rbx = s.read .rbx

end Silmaril.Libc.Ptmalloc.ReusedArena.Pinned
