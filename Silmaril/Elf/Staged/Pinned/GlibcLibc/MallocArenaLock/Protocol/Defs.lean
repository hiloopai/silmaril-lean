module

public import Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Defs
public import Silmaril.Process.Mt.Defs

/-! # The 0/1/2 arena-lock protocol over interleavings

An abstract transition system for one arena lock word shared by any number
of threads. Its state is the word (`LockWord`: 0, 1 or 2) and a ghost
*phase* for every thread id. Each transition is one thread's step at one
of the pinned lock's linearization points, or a ghost move that touches
neither the word nor ownership:

| Step | Thread phase | Word | Pinned instruction |
| --- | --- | --- | --- |
| `begin` | `out` → `fast` | — | reaching the inlined `lock cmpxchg` at `0xad7dd` |
| `fastAcquire` | `fast` → `held` | 0 → 1 | the `lock cmpxchg` succeeding |
| `fastFail` | `fast` → `slow` | 1, 2 kept | the `lock cmpxchg` failing |
| `exchange` | `slow` → `held` (read 0) / `waiting` | := 2 | `xchg [rdi], eax` at `0x98fd0` |
| `peek` | `slow` → `waiting` | — | the helper's entry seeing 2 (`je 98fd6`) |
| `block` | `waiting` → `blocked` | 2 | `FUTEX_WAIT_PRIVATE` blocking |
| `again` | `waiting` → `slow` | not 2 | `FUTEX_WAIT_PRIVATE` returning `-EAGAIN` |
| `resume` | `blocked` → `slow` | — | a spurious wake-up |
| `release` | `held` → `waking` (read 2) / `out` | := 0 | `xchg [r12], edx` at `0xad7ff` |
| `wake` | `waking` → `out`; at most one `blocked` → `slow` | — | `FUTEX_WAKE_PRIVATE` with `n = 1` |

`peek` is unguarded: the helper reads the word with a plain load some steps
before it acts on it, so the value it saw may be stale by then. `wake`, like
the process model's `FUTEX_WAKE`, may wake **no** thread even when some are
blocked; it is not strengthened here, so nothing in this file says a waiter
is ever woken. A woken thread goes back to `slow` and competes again: the
wake does not hand it the lock.

`release` is only defined for a `held` thread: that the thread executing the
pinned release is the current owner is a *client* fact, which the concrete
bridge (`Safety`) takes as a premise rather than proving.

The ownership invariant `Inv` ties the word to the ghost phases: there is an
abstract `Lock` that the word represents (0 is free; 1 and 2 are held), and
the threads in phase `held` are exactly its owner. Mutual exclusion and the
0/1/2 reading are consequences (`Protocol.Thms`).
-/

@[expose] public section

namespace Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol

open Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock (LockWord Lock Represents)
open Silmaril.Process.Mt (upd)

/-- Where a thread is in the protocol of one arena lock. -/
inductive Phase where
  /-- Not taking or holding this lock. -/
  | out
  /-- About to run the inlined `lock cmpxchg`. -/
  | fast
  /-- In the slow path, on the way to (or at) the exchange of 2. -/
  | slow
  /-- On the way to (or at) `FUTEX_WAIT_PRIVATE` with expected value 2. -/
  | waiting
  /-- Blocked in `FUTEX_WAIT_PRIVATE` on the word. -/
  | blocked
  /-- Holding the lock: from a successful acquire to the release exchange. -/
  | held
  /-- Released after reading 2, on the way to `FUTEX_WAKE_PRIVATE`. -/
  | waking
  deriving DecidableEq, Repr

/-- The protocol state: the lock word and every thread's ghost phase. -/
structure St where
  word : LockWord
  phase : Nat → Phase

/-- The phases after a `FUTEX_WAKE` that woke `ws`: each goes back to `slow`. -/
def wakePhases (phase : Nat → Phase) (ws : List Nat) : Nat → Phase :=
  fun u => if u ∈ ws then .slow else phase u

/-- **One protocol transition** of thread `t`. -/
inductive Step : St → St → Prop
  | begin {s : St} {t : Nat} (h : s.phase t = .out) :
      Step s ⟨s.word, upd s.phase t .fast⟩
  | fastAcquire {s : St} {t : Nat} (h : s.phase t = .fast) (free : s.word = .unlocked) :
      Step s ⟨.locked, upd s.phase t .held⟩
  | fastFail {s : St} {t : Nat} (h : s.phase t = .fast) (busy : s.word ≠ .unlocked) :
      Step s ⟨s.word, upd s.phase t .slow⟩
  | exchange {s : St} {t : Nat} (h : s.phase t = .slow) :
      Step s ⟨.contended, upd s.phase t (if s.word = .unlocked then .held else .waiting)⟩
  | peek {s : St} {t : Nat} (h : s.phase t = .slow) :
      Step s ⟨s.word, upd s.phase t .waiting⟩
  | block {s : St} {t : Nat} (h : s.phase t = .waiting) (two : s.word = .contended) :
      Step s ⟨s.word, upd s.phase t .blocked⟩
  | again {s : St} {t : Nat} (h : s.phase t = .waiting) (other : s.word ≠ .contended) :
      Step s ⟨s.word, upd s.phase t .slow⟩
  | resume {s : St} {t : Nat} (h : s.phase t = .blocked) :
      Step s ⟨s.word, upd s.phase t .slow⟩
  | release {s : St} {t : Nat} (h : s.phase t = .held) :
      Step s ⟨.unlocked, upd s.phase t (if s.word = .contended then .waking else .out)⟩
  | wake {s : St} {t : Nat} {ws : List Nat} (h : s.phase t = .waking) (distinct : ws.Nodup)
      (one : ws.length ≤ 1) (blocked : ∀ u ∈ ws, s.phase u = .blocked) :
      Step s ⟨s.word, wakePhases (upd s.phase t .out) ws⟩

/-- Protocol runs. -/
abbrev Reach : St → St → Prop := Relation.ReflTransGen Step

/-- **The 0/1/2 ownership invariant**: the word represents an abstract lock
(`unlocked` is free; `locked` and `contended` are held), and the threads in
phase `held` are exactly that lock's owner. -/
def Inv (s : St) : Prop :=
  ∃ lock : Lock, Represents s.word lock ∧ ∀ t, s.phase t = .held ↔ lock = .held t

/-- A correctly initialized arena lock: the word is 0 and no thread holds it. -/
def Init (s : St) : Prop := s.word = .unlocked ∧ ∀ t, s.phase t ≠ .held

/-- The initial state with every thread `out`. -/
def start : St := ⟨.unlocked, fun _ => .out⟩

end Silmaril.Elf.Staged.Pinned.GlibcLibc.MallocArenaLock.Protocol
