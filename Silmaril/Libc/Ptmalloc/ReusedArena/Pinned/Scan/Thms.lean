module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Pinned.Scan.Defs
public import Silmaril.Libc.Ptmalloc.ReusedArena.Thms
public import Silmaril.Elf.Staged.Pinned.GlibcLibc.Thms
import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned.Scan
import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Pinned.Code

/-! # The pinned scan refines the IR, one instruction at a time, under a changing memory

**What is proved.** Start the pinned code at the entry of an IR state `st₀` (`Corr`: RIP at the
block, `rbx` the arena, `r12` the arena to avoid, `ecx = 0`, `edx = 1`). Run any chain of
decoded pinned instructions (`Steps`), each against a memory the environment picks for it
alone. Then:

* `steps_prefix`: the accesses the chain made, with the answers its memories gave, are the
  accesses of whole IR blocks from `st₀` followed by a prefix of the current block.
* `steps_reach`: if the chain stops at a block entry, the IR reaches that block's state, on the
  arena in `rbx`, with exactly those accesses.
* `steps_out`: if it stops at `out:`, the IR scan has run to completion with `acquired` on the
  arena in `rbx` (only a successful trylock reaches `out:` in this code).
* `steps_waited`: if it stops at `wait` and the blocking lock satisfies `LockContract`, the IR
  scan completes with `waited` on that arena.

**Under a changing cursor.** Nothing above assumes the cursor or the links are stable: other
threads may change `next_to_use`, any `next` and any mutex word between any two instructions
(including between the `step` block's `next` load and its cursor reload). Every chain, under
every such interference, is simulated by the IR with the observed answers. What *does* need
stability is termination and the one-pass order: `pinned_stable_bound` and `pinned_stable_out`
transfer `stable_bound` and `stable_runs` to the pinned code only when the observed answers
happen to be those of a fixed ring and cursor (`Stable`). Outside such traces nothing here
bounds the number of blocks: if the cursor keeps moving away, the scan may run forever, and
the IR (and the code) admit that.

**Published arenas.** `pinned_live` transfers `live_reach`: if each observed answer is a
published arena whenever it was loaded from one (`LiveEnv`), every arena the chain touched is
published. That x86-TSO loads in this program only observe published arenas (the two ordered
stores of `_int_new_arena`, no tearing of aligned 8-byte loads) is that separate premise; it is
not derived here from `Process.Mt` or any memory model.

**What is not proved.**
* Process fetch: `code_pinned` shows the instruction table is the decode of the hashed file's
  bytes; that the process image at `base + off` holds those bytes is not shown (`Steps`
  executes decoded instructions, not fetched ones).
* Whole-helper refinement: the entry (first cursor load, `&main_arena` default), `out:` and
  `wait` are outside the chain; `wait` enters only through the named `LockContract`.
* The lock protocol behind the trylock's answer (the meaning of the word values, ownership,
  unlock, wake-ups) and the blocking lock's protocol (`__lll_lock_wait_private`).
* Faults: a chain consists of retired instructions only; nothing shows loads never fault.
-/

@[expose] public section

namespace Silmaril.Libc.Ptmalloc.ReusedArena.Pinned

open Silmaril.Elf Silmaril.Elf.Staged.Pinned.GlibcLibc
open Silmaril.X86

variable {base : Word} {av : Addr} {st₀ : St} {s₀ s : State} {es : List Ev}

/-- The instruction table is the decode of the hashed file's bytes: each entry lies in a
binary-validated block (`head`, `step`, `avoid` or the skip). -/
theorem code_pinned {off : Nat} {p : Atomic9.Instr × Nat} (h : scanCode off = some p) :
    ∃ start bytes, CodeAt F start bytes ∧ start ≤ off ∧ off - start + p.2 ≤ bytes.length ∧
      Atomic9.decode (bytes.drop (off - start)) = some p :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.code_pinned h

/-- **Prefix.** Every chain's accesses are whole IR blocks followed by part of the next. -/
theorem steps_prefix (h₀ : Corr base av st₀ s₀) (h : Steps base s₀ es s) :
    ∃ k st es₁ es₂, Reach av k st₀ es₁ st ∧ es = es₁ ++ es₂ ∧
      ∃ es₃ r, (block av st).Runs (es₂ ++ es₃) r :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.steps_prefix h₀ h

/-- **Block entries.** A chain that stops at block `p`'s entry is the IR reaching `(p, a)`. -/
theorem steps_reach {p : Pc} (h₀ : Corr base av st₀ s₀) (h : Steps base s₀ es s)
    (at_ : s.rip = base + BitVec.ofNat 64 (pcAddr p)) :
    ∃ k a, Reach av k st₀ es (p, a) ∧ Corr base av (p, a) s :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.steps_reach h₀ h at_

/-- **Acquired exit.** A chain that stops at `out:` is a complete IR scan ending `acquired`. -/
theorem steps_out (h₀ : Corr base av st₀ s₀) (h : Steps base s₀ es s)
    (out : s.rip = base + BitVec.ofNat 64 outAddr) :
    ∃ a, Runs av st₀ es (.acquired a) ∧ (s.read .rbx).toNat = a :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.steps_out h₀ h out

/-- **Waited exit, under the named lock contract.** -/
theorem steps_waited {s' : State} {Lock : State → State → Prop}
    (contract : LockContract base Lock) (h₀ : Corr base av st₀ s₀) (h : Steps base s₀ es s)
    (at_ : s.rip = base + BitVec.ofNat 64 waitAddr) (hl : Lock s s') :
    ∃ a, Runs av st₀ (es ++ [⟨.lock a, ()⟩]) (.waited a) ∧
      s'.rip = base + BitVec.ofNat 64 outAddr ∧ (s'.read .rbx).toNat = a :=
  Proofs.Libc.Ptmalloc.ReusedArena.Pinned.steps_waited contract h₀ h at_ hl

/-- **Stable bound, in the pinned code.** If the answers a chain observed are those of a fixed
ring `c :: rest` and cursor `c`, the chain has passed at most `2 (rest.length + 1) + 1` block
entries. -/
theorem pinned_stable_bound {link : Addr → Addr} {c : Addr} {rest : List Addr} {p : Pc}
    (hr : IsRing link (c :: rest)) (h₀ : Corr base av (.head, c) s₀) (h : Steps base s₀ es s)
    (at_ : s.rip = base + BitVec.ofNat 64 (pcAddr p)) (env : ∀ x ∈ es, Stable link c x) :
    ∃ k a, Reach av k (.head, c) es (p, a) ∧ k ≤ 2 * (rest.length + 1) + 1 := by
  obtain ⟨k, a, hk, _⟩ := steps_reach h₀ h at_
  exact ⟨k, a, hk, stable_bound hr hk env⟩

/-- **Stable acquired exit, in the pinned code.** With stable answers, a chain that reaches
`out:` holds the `i`-th ring arena after probing exactly the first `i + 1`. -/
theorem pinned_stable_out {link : Addr → Addr} {c : Addr} {rest : List Addr}
    (hr : IsRing link (c :: rest)) (h₀ : Corr base av (.head, c) s₀) (h : Steps base s₀ es s)
    (out : s.rip = base + BitVec.ofNat 64 outAddr) (env : ∀ x ∈ es, Stable link c x) :
    ∃ i, ∃ hi : i < (c :: rest).length, (s.read .rbx).toNat = (c :: rest)[i] ∧
      probes es = (c :: rest).take (i + 1) := by
  obtain ⟨a, hrun, rbx⟩ := steps_out h₀ h out
  rcases stable_runs hr hrun env with ⟨i, hi, he, hp, _⟩ | ⟨he, _⟩ <;> cases he
  exact ⟨i, hi, rbx, hp⟩

/-- **Published arenas, in the pinned code.** With `LiveEnv` answers from a published start, the
arena at every block entry and every arena the chain touched are published. -/
theorem pinned_live {P : Published} {p : Pc} (hs : P.mem st₀.2) (h₀ : Corr base av st₀ s₀)
    (h : Steps base s₀ es s) (at_ : s.rip = base + BitVec.ofNat 64 (pcAddr p))
    (env : ∀ x ∈ es, LiveEnv P x) :
    P.mem (s.read .rbx).toNat ∧ ∀ x ∈ es, ∀ a, x.1.arena = some a → P.mem a := by
  obtain ⟨k, a, hk, hc⟩ := steps_reach h₀ h at_
  rw [hc.rbx]; exact live_reach hk hs env

end Silmaril.Libc.Ptmalloc.ReusedArena.Pinned
