# How many retries can a finite pool of CAS increments take?

On the release/acquire (RA) and strong sequentially consistent (SC)
pools, **N workers finish with counter N and return each number
from 0 through N−1 exactly once**. Each increment takes effect at
its successful compare-and-swap (CAS). There are at most
**N(N−1)/2 mismatches** in total. Every order of winners can attain
that bound on both machines.

[Neel Krishnaswami][credit] wrote *ssa-v2*, the [original increment][source],
its [resource rules][release] and the RA pool. In
`notes/concurrent/ra/cas.md` §7.3, a mismatch supplies the next
expectation. The example table explains how a second thread can
receive an intermediate value. The [earlier guide][comparison] gives
the exact hypotheses for progress between successive mismatches.
The finite-pool conservation, termination and sharpness proofs here
are new Silmaril results.

The [released loop][source] is from `lean/SSA/RA/Atomic/Counter.lean`
at `23870e57b5cdd0dd9ca090d0188d955921877f3e`. Section 7.3 and the
definitions from `vsucc` through `incr` are unchanged at
[`ccc6d3b1faa9648dbc227b94780c371d2d76cc27`][later].
The [RA CAS rule][cas] and [strong SC comparison][sc] implement the
machines of §§1–2.1. The proof keeps both reply tags and every
mismatch value.

## Starting from the pool

Take any finite roster, including main. Each worker has the **same**
`Tree.forget (Atomic.incr (Atomic.CASUse.IFml A) l)`. They share the
cell at `l` and each starts by expecting 0. Names have decidable
equality and form an infinite type. Since main is a worker, N ≥ 1.

- Strong SC starts with 0 at `l`.
- RA starts with one message, 0 at any positive timestamp `t`. Its
  publication and each worker’s view have timestamp `t` **at this
  location**. Other coordinates may differ. No chain or currency
  condition is imposed on other locations.

Every other history is unchanged. At the end, RA has exactly the
messages 0 through N at consecutive timestamps `t` through `t + N`.
Worker `i`’s final timestamp at the cell is `t + rank i + 1`, where
`rank i` is the number it replaced. Earlier winners can still have
older views. The heap of last values agrees with the strong SC update.

The completed **thread trees** are return nodes carrying the permutation.
The ordinary scheduler returns only main’s number. Its possible results
are precisely 0 through N−1. The [sequential client][sequential] instead
returns the second call’s number. The [two-thread client][pair] uses
half tokens, stops the child and joins. That join merges the views.

## Why does a stale read make progress?

Let `w` be the number of successful writes and `k` the scheduled
worker’s expectation. Its view at `l` has timestamp `t + k`.
The messages have no holes, and each publishes its own timestamp.

| Condition | RA | Strong SC |
| --- | --- | --- |
| `k = w` | Write `w + 1`, publish, return `w` | Write `w + 1`, return `w` |
| `k < w` | Read any `j` with `k < j ≤ w`, acquire its publication, retry with `j` | Retry with `w` |

On RA an earlier matching message has an occupied successor slot.
A mismatch cannot report the expected value. The view excludes
earlier messages, and the exception for reading the last message
cannot take the worker backwards. The [three-worker test][client]
reaches a state with `k = 0` and `w = 2` by actual forks and pool
steps. It constructs **both** RA replies 1 and 2. Strong SC on the
projected heap can report only 2.

## Why is the bound tight?

After every step, completed workers have distinct ranks covering
0 through `w − 1`, and the number `p` still pending satisfies
`p + w = N`. The [proof][budget] counts the remaining comparisons by

```text
p(p+1)/2 + sum over pending workers i of (w − expectation i).
```

A success removes a current worker and adds one unseen write for the
others. This spends exactly one unit. A mismatch from `k` to `j`
spends `j − k ≥ 1`. The initial budget is N(N+1)/2 and every
complete schedule contains N successes. The retry bound also holds
at every prefix.

To attain it, [choose any order][sharp]. After each write let all
remaining workers catch up by one before scheduling the next winner.
Every step spends exactly one unit. This strategy reads the latest
value even on RA. The [totality proof][total] excludes bottom,
reachable faults, deadlocks and infinite runs. It needs no fairness
assumption because every legal pool step spends budget and the
scheduler has no idle step.

## Which starts are reachable?

The main theorem takes **any initialized roster**. For every N ≥ 1,
`forked` constructs the same N−1 actual forks on both machines,
starting with the counter already initialized. Schedule main first
until it has created all children. `fork_returns` extends this
prefix to a counted exit for each possible main result.

This is an existence proof for a raw fork tree. It does not assert
that every initial roster is reachable, that forks always precede
comparisons, or that the raw tree has a protocol derivation. There
is no join in this witness. Children end at their return nodes, and
the pool can exit only once all threads have ended. The retry bound
counts the comparison interval alone. Arbitrary earlier counter
histories, further writers, repeated calls, weak CAS with spurious
failures, finite-width wraparound and hardware progress are outside
the theorem.

## API and checks

Import [`Silmaril.SSA.CASMany.Thms`][api]. Names are in `SSA.CASMany`.

| Header | Main declarations |
| --- | --- |
| [Initial state and progress][api] | `roster_iff`, `init_ra`, `frame_values`, `ra_total`, `sc_total` |
| [Counting][count] | `conserve`, `win_cost`, `miss_cost`, `Run.prefix_bound`, `sharp`, `retries` |
| [Pool steps][step] | `round`, `success`, `mismatch`, `ra_step`, `ra_realize`, `sc_step` |
| [Runs and returns][run] | `ra_count`, `sc_count` relate counted paths to native exits. `ra_complete`, `sc_complete` give the permutation and bound. `ra_sharp`, `sc_sharp` realize any permutation. `ra_returns_iff`, `sc_returns_iff` give the observable results. |
| [Fork prefix][fork] | `forked`, `fork_returns` |

The following client constructs a longest RA run with main last.
Use `ra_total hs start` to exclude infinite schedules from the same input.

```lean
module
import Silmaril.SSA.CASMany.Thms

open SSA RAV CASMany

example {s : Finset (Thr ℕ)} {l t : ℕ} {frame m : Mem ℕ}
    {d : Pool ℕ × Views ℕ} (hs : RState l s t frame (initial s) d m)
    (size : s.card = 4) :
    ∃ U n, RPoolExitsN9BA (Atomic.mach ℕ) 10 d m ∅ (.num 3) U n := by
  have r := ra_attain hs (show 3 < s.card by omega)
  rw [size] at r
  exact r
```

```sh
make check CHECK_TARGETS="+Silmaril.SSA.CASMany.Thms +Silmaril.SSA.CASCounterPair.Thms +Silmaril.SSA.CASCounterTermination.Thms"
for t in cas-many cas-counter-pair cas-counter-termination; do
  lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/$t/Client.lean
done
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/cas-many/Owners.lean
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CASMany
lake env leanchecker --fresh Silmaril.SSA.CASMany.Thms
```

The zero counts ported source topics. The audit follows private imports.
The [owner check][owners] tests all authored declarations and compares
types and proof bodies of repeated Lean-generated simplifier lemmas.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[source]: ../../../../Silmaril/SSA/KrishnaswamiCASUse/RA/Atomic/Counter/Defs.lean
[release]: ../krishnaswami-cas-use.md
[later]: ../krishnaswami-ra-end-runs.md
[comparison]: cas-use-23870e57.md
[cas]: cas-outcomes.md
[sc]: mixed-sc-bounds.md
[sequential]: ../../../../Silmaril/SSA/CASCounterTermination/README.md
[pair]: ../../../../Silmaril/SSA/CASCounterPair/README.md
[budget]: ../../../../Silmaril/Proofs/SSA/CASMany/Budget.lean
[sharp]: ../../../../Silmaril/Proofs/SSA/CASMany/Sharp.lean
[total]: ../../../../Silmaril/Proofs/SSA/CASMany/Total.lean
[api]: ../../../../Silmaril/SSA/CASMany/Thms.lean
[count]: ../../../../Silmaril/SSA/CASMany/Count/Thms.lean
[step]: ../../../../Silmaril/SSA/CASMany/Step/Thms.lean
[run]: ../../../../Silmaril/SSA/CASMany/Run/Thms.lean
[fork]: ../../../../Silmaril/SSA/CASMany/Fork/Thms.lean
[client]: ../../../../tests/ssa/cas-many/Client.lean
[owners]: ../../../../tests/ssa/cas-many/Owners.lean
