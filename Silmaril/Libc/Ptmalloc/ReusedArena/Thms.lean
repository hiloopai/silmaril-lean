module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Defs
import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Scan
import Silmaril.Proofs.Libc.Ptmalloc.ReusedArena.Publish

/-! # ptmalloc `reused_arena`: what the scan does, under two separate hypotheses

**Stable ring** (`stable_*`). If, during one scan, every `next` load returned the link of a
fixed ring `c :: rest` and every cursor load returned `c`, then the scan probes the ring once,
in order from `c`: it acquires the `i`-th arena after `i` failed trylocks, or, after all
`rest.length + 1` trylocks failed, waits on `c` (or on `c`'s successor when `c` is the arena to
avoid). It runs at most `2 (rest.length + 1) + 1` whole blocks before its exiting block. This
is a claim about traces whose answers happen to be stable; it is not a snapshot property of
the C program, and nothing here shows that concurrent threads leave the ring stable.

**Live successors** (`live_*`). Without any stability, if every answer is a published arena
whenever the loaded-from arena is published (`LiveEnv`), every arena the scan touches and the
arena it holds on exit are published, and each access lies inside that arena's
`malloc_state`, naturally aligned (`footprint_aligned`). This is a safety claim only: no
termination, no order and no fairness. A run where publication keeps moving the cursor or
links can fail to terminate, and the IR admits it.

**Publication** (`publish*`). `_int_new_arena`'s two stores keep the published list closed
under links after each store (`publish₁_closed`, `publish₂_closed`), and turn a ring into the
ring with the new arena after `main_arena` (`publish₂_ring`). That readers observe these store
states in order (x86-TSO store order and load order, `atomic_write_barrier`) is the assumption
that connects publication to `LiveEnv`; publication visibility is **not** proved here under the
`Process.Mt` TSO model (or any memory model), nor is the behaviour of aligned plain loads.

**Out of scope.** Faults (the IR has none: a fault on a non-published address is excluded by
`LiveEnv`, not proved impossible for arbitrary memory), linearizability of the scan (it is not
atomic and has no linearization point here), termination and fairness outside stable
traces, the lock protocol behind `trylock`/`lock`, signals (an asynchronous handler that
re-enters `malloc` is not modelled), and the `out:` bookkeeping.
-/

@[expose] public section

namespace Silmaril.Libc.Ptmalloc.ReusedArena

variable {link : Addr → Addr} {c av : Addr} {rest : List Addr}

/-- **Stable termination bound.** -/
theorem stable_bound (hr : IsRing link (c :: rest)) {k : Nat} {es : List Ev} {t : St}
    (h : Reach av k (.head, c) es t) (env : ∀ x ∈ es, Stable link c x) :
    k ≤ 2 * (rest.length + 1) + 1 :=
  Proofs.Libc.Ptmalloc.ReusedArena.stable_bound hr h env

/-- **Stable one pass.** -/
theorem stable_runs (hr : IsRing link (c :: rest)) {es : List Ev} {e : Exit}
    (h : Runs av (.head, c) es e) (env : ∀ x ∈ es, Stable link c x) :
    (∃ i, ∃ hi : i < (c :: rest).length, e = .acquired (c :: rest)[i] ∧
        probes es = (c :: rest).take (i + 1) ∧
        ∃ es₁, es = es₁ ++ [⟨.trylock (c :: rest)[i], true⟩] ∧ AllFailed es₁) ∨
      (e = .waited (if c = av then link c else c) ∧ probes es = c :: rest ∧ AllFailed es) :=
  Proofs.Libc.Ptmalloc.ReusedArena.stable_runs hr h env

/-- In a stable scan no arena is probed twice. -/
theorem stable_probes_nodup (hr : IsRing link (c :: rest)) {es : List Ev} {e : Exit}
    (h : Runs av (.head, c) es e) (env : ∀ x ∈ es, Stable link c x) : (probes es).Nodup := by
  rcases stable_runs hr h env with ⟨i, _, _, hp, _⟩ | ⟨_, hp, _⟩ <;> rw [hp]
  · exact hr.nodup.sublist (List.take_sublist _ _)
  · exact hr.nodup

/-- **Live successors.** Every arena a partial scan touches, and the arena it is at, is
published. -/
theorem live_reach {P : Published} {k : Nat} {s t : St} {es : List Ev} (h : Reach av k s es t)
    (hs : P.mem s.2) (env : ∀ x ∈ es, LiveEnv P x) :
    P.mem t.2 ∧ ∀ x ∈ es, ∀ a, x.1.arena = some a → P.mem a :=
  Proofs.Libc.Ptmalloc.ReusedArena.live_reach h hs env

/-- **Live successors**, for a complete scan: the held arena is published too. -/
theorem live_runs {P : Published} {s : St} {es : List Ev} {e : Exit} (h : Runs av s es e)
    (hs : P.mem s.2) (env : ∀ x ∈ es, LiveEnv P x) :
    (∀ x ∈ es, ∀ a, x.1.arena = some a → P.mem a) ∧ P.mem e.arena :=
  Proofs.Libc.Ptmalloc.ReusedArena.live_runs h hs env

/-- Accesses to a published arena stay inside its `malloc_state` and are naturally aligned
(4 bytes for the mutex, 8 bytes for `next`). -/
theorem footprint_aligned {P : Published} (cursorAddr : Nat) {r : Req} {a : Addr}
    (hr : r.arena = some a) (hp : P.mem a) :
    a ≤ (r.footprint cursorAddr).1 ∧
      (r.footprint cursorAddr).1 + (r.footprint cursorAddr).2 ≤ a + stateSize ∧
      (r.footprint cursorAddr).1 % (r.footprint cursorAddr).2 = 0 :=
  Proofs.Libc.Ptmalloc.ReusedArena.footprint_aligned cursorAddr hr hp

/-- The first store of `_int_new_arena` keeps the published list closed. -/
theorem publish₁_closed {pub : List Addr} {main a : Addr} (h : Closed link pub)
    (fresh : a ∉ pub) : Closed (publish₁ link main a) pub :=
  Proofs.Libc.Ptmalloc.ReusedArena.publish₁_closed h fresh

/-- After the second store, the list with the new arena is closed. -/
theorem publish₂_closed {pub : List Addr} {main a : Addr} (h : Closed link pub)
    (hm : main ∈ pub) (fresh : a ∉ pub) : Closed (publish₂ link main a) (a :: pub) :=
  Proofs.Libc.Ptmalloc.ReusedArena.publish₂_closed h hm fresh

/-- Publication inserts the new arena into the ring right after `main_arena`. -/
theorem publish₂_ring {main a : Addr} (hr : IsRing link (main :: rest))
    (fresh : a ∉ main :: rest) : IsRing (publish₂ link main a) (main :: a :: rest) :=
  Proofs.Libc.Ptmalloc.ReusedArena.publish₂_ring hr fresh

end Silmaril.Libc.Ptmalloc.ReusedArena
