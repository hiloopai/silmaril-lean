# When an ignored CAS changes the next reply

[Neel Krishnaswami][notice] gives the following test in *ssa-v2*,
`concurrent/ra/cas.md` §§5.4 and 8.1. It separates two programs
even when the observer sees **only the reply and the final memory**.
The [Silmaril proof][api] uses the same RA machine as the
[comparison of single steps](cas-outcomes.md).

## Two messages, one location

Write 0 at time 1 and 1 at time 2. Each message publishes its timestamp.
`publish` constructs the second message by a successful CAS. The
observer is still at time 1.

| What the observer runs | Possible mismatch replies |
| --- | --- |
| `cas(l, 5, 6)` | 0 or 1 |
| `cas(l, 0, 0)`, ignore its reply, then `cas(l, 5, 6)` | 1 only |

The prefix cannot fail on 0 because 0 matches. It cannot write there
because time 2 is occupied. So it fails on 1, acquires time 2 and
leaves memory exactly as it was. The continuation can no longer read
time 1. A test using only the first operation's change to memory would
miss the difference.

Use `prefix_iff` for the unique prefix outcome, `shared_reply` for
the common mismatch and `separates` to exclude the old reply from
every two-step execution. `exits_differ` checks the distinction on
[program trees][defs] in `Machine.ExitsTo`, which quotients private
names. The prefix reply and the final view are hidden. The proof works
for any two distinct messages provided the old value differs from the
continuation's expected value.

## Why ownership matters

An ordinary owned read at a **current** view returns the last value
without changing the view. At the location, currency means the view
covers the last timestamp and the whole last publication. With those
two hypotheses, `current_iff` gives the analogous test for a CAS
mismatch, even on a history with gaps. A fractional atomic token only
guarantees the first timestamp has been seen. The [shared operation
rules](../krishnaswami-cas.md) therefore make no promise that a
same-value CAS can be discarded.

## Public client

Build with `lake --wfail build +Silmaril.SSA.CASDiscard.Thms`.
Save the example as `Client.lean` and run `lake env lean Client.lean`.

```lean
import Silmaril.SSA.CASDiscard.Thms

open SSA SSA.Nom SSA.RAV SSA.CASDiscard

example (l : ℕ) :
    ∃ m : Mem ℕ,
      (Atomic.mach ℕ).ExitsTo (direct l (.num 5) (.num 6) (RA.View.pt l 1))
        m (Res.mk ∅ (.inl (.num 0), m)) ∧
      ¬ (Atomic.mach ℕ).ExitsTo (prefixed l (.num 0) (.num 5) (.num 6) (RA.View.pt l 1))
        m (Res.mk ∅ (.inl (.num 0), m)) := by
  let h := history l (.num 0) (.num 1)
  let m : Mem ℕ := FMap.single l ⟨h⟩
  have e : m.val l = some ⟨h⟩ := FMap.val_single_self ..
  exact ⟨m, exits_differ e (by simp) (by simp)⟩

example (l : ℕ) (V : RA.View ℕ) (m : Mem ℕ) (h : Hist ℕ)
    (e : m.val l = some ⟨h⟩) (ht : h.lastTs ≤ V.ts l) (hv : h.lastVw ≤ V) :
    (RAV.mach ℕ).step ⟨SSA.Std.SEOpD16.read, (l, V)⟩ m =
      some {Res.mk ∅ ((h.lastVal, V), m)} := by
  rw [RAV.step_read e ht, RA.View.sup_eq_left hv]
  rfl
```

The separation concerns returning executions with no intervening
thread. It refutes unrestricted discard. The proposed **one-way**
inclusion for every continuation and simulation along larger views
are different claims. The [one-way rule](cas-view-refinement.md) proves
inclusion for a mismatch-only prefix and a safe direct continuation.
See the [revision guide](dec16-latest.md)
for the source and the limits of the atomic triples.

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/CASDiscard/Thms.lean
[defs]: ../../../../Silmaril/SSA/CASDiscard/Defs.lean
