# Does Neel Krishnaswami’s two-increment counter terminate?

**Yes on the release/acquire (RA) pool and on strong SC.** Every returning
run gives **1** and leaves **2** at the single fresh location. On RA there
are exactly four pool steps. On either of the two weaker machines below the
same client can also run forever.

[Neel Krishnaswami][notice] wrote *ssa-v2*, the machine, the
[program][source] and its [resource and safety proofs][release]. This
topic adds operational proofs in Silmaril. It uses the unchanged client
from `lean/SSA/RA/Atomic/{Counter,InstCounter}.lean` at
`23870e57b5cdd0dd9ca090d0188d955921877f3e`. See
`notes/concurrent/ra/cas.md` §§1.2, 2.1, 7.3 and 7.5 at that revision
(SHA-256 `a37689945be93abfde3fc51c62183df9420eef36ae326cfbc5b011b9ad3cdcb1`).
[Krishnaswami’s original theorem][comparison] bounds the result by
membership in the natural numbers and excludes faults. The exact exit,
termination and divergence results below are new.

## What does the scheduler choose?

`program` is `Tree.forget (Atomic.counterUse (Atomic.CASUse.IFml A))`.
The two increments run **in sequence in the main thread**. Each starts
by expecting 0. Failure passes the observed value to the next comparison.
Success returns the value replaced. The first return is ignored.

| RA pool step | Reply | Counter after the step | Timestamp in the main view |
| --- | --- | --- | --- |
| Allocate at 0 | Fresh name `l` | 0 | `t` |
| Compare 0, write 1 | Success | 1 | `t + 1` |
| Compare 0, try to write 1 | Mismatch, 1 | 1 | `t + 1` |
| Compare 1, write 2 | Success | 2 | `t + 2` |

Quantify over any infinite name type with decidable equality, any finite
RA memory `m`, any initial view `V`, and all steps of `Atomic.mach`
in the released pool. Every name outside the nominal supports of **both**
`m` and `V`, and every `t > 0`, is possible. Being outside the memory
domain alone does not suffice. No initial chain or view invariant is
required on other locations. No fairness or progress premise is needed.

The [tree proof][tree] establishes empty support and unfolds the
source dagger at each comparison. The [pool proof][pool] inverts even
noncanonical allocation outcomes and uses the [existing CAS results][retry].
In this client, the view always covers the last timestamp and its
publication. A mismatch can leave that view unchanged. The history is
consecutive, so each success appends at the next timestamp. The
[termination proof][tail] excludes a thread at bottom, an infinite
succession of pool steps and a reachable stuck state. Krishnaswami’s
`CASUse.counterUse_not_faults` supplies fault freedom.

## Public API

Import [`Silmaril.SSA.CASCounterTermination.Thms`](Thms.lean).
All names below are in `SSA.CASCounterTermination`.

| Declaration | Guarantee |
| --- | --- |
| `total` | No RA pool fault, deadlock or divergence from `initial V`. |
| `exitsN_iff`, `exitsV_iff`, `exits_iff` | Exact [`Outcome`](Defs.lean) for counted, view-carrying and ordinary exits. The converse constructs the run for the specified fresh name and timestamp. |
| `returns` | A return from every input with starting timestamp 1. |
| `latest`, `Outcome.heap` | The new history ends at 2, every other history is unchanged, and the new location was absent. The final view is `V.set l (t + 2)`. |
| `outcomes` | The image of those concrete exits in `outR`, which hides the final view and identifies results modulo renaming of private names. |

## Which weaker choices break termination?

The [comparison API](Comparison/Thms.lean) runs the same erased tree on
three view-free machines. All three exit equivalences construct a return
for every name fresh for the input. Their forward implications apply even
if arbitrarily many failed attempts precede an exit.

| Machine | Termination or infinite execution | Concrete exits |
| --- | --- | --- |
| Existing `MixedSCBounds.strong` | `strong_total` lifts bad runs to RA using [`strong_below`][lower]. | `strong_exits_iff` |
| Existing `MixedSCBounds.flat` (SC♭ of §2.1) | `flat_diverges`. After the first success, the log retains 0 and 1. When expecting 0, read 1. When expecting 1, read 0. Repeat. | `flat_exits_iff` gives the log 2, 1, 0, newest first. |
| Silmaril’s [`weak`](Comparison/Defs.lean) | `weak_diverges`. The first attempt can fail with 0 on every turn. `weak_cas` characterizes the extra read-only outcome. | `weak_exits_iff` gives the same heap as strong SC. |

These are [cycles of actual pool steps][cycles]. SC♭ always returns a
**different** value on failure, even during the cycle. In `weak` the
reply can **equal** the expectation. Both schedules keep running the
only thread. RA rules out the first cycle by the view and the second by
the [mismatch rule][outcomes]. The weak heap is an abstract comparison
with unbounded spurious failures, with no hardware or language-level
progress contract.

The result covers the closed client. It does not bound retries under
additional writers, model idle scheduler ticks, establish lock progress,
or strengthen the general resource triple for an open increment.

## Reproduce

The [named clients][client] check the original program, a chosen starting
timestamp of 5, an excluded name, and simultaneous returning and diverging
possibilities on the weaker machines.

```sh
lake build --wfail +Silmaril.SSA.CASCounterTermination.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/cas-counter-termination/Client.lean
lake env leanchecker --fresh Silmaril.SSA.CASCounterTermination.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CASCounterTermination
```

The audit counts zero **ported source topics** for this independent
extension. It checks every module under both topic directories and
follows private proof dependencies.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[source]: ../KrishnaswamiCASUse/RA/Atomic/Counter/Defs.lean
[release]: ../../../docs/ssa/ssa-v2/krishnaswami-cas-use.md
[comparison]: ../../../docs/ssa/ssa-v2/comparisons/cas-use-23870e57.md
[outcomes]: ../../../docs/ssa/ssa-v2/comparisons/cas-outcomes.md
[retry]: ../CASRetry/Thms.lean
[tree]: ../../Proofs/SSA/CASCounterTermination/Program.lean
[pool]: ../../Proofs/SSA/CASCounterTermination/Counter.lean
[tail]: ../../Proofs/SSA/CASCounterTermination/Tail.lean
[cycles]: ../../Proofs/SSA/CASCounterTermination/Cycles.lean
[lower]: ../MixedSCBounds/Pool/Thms.lean
[client]: ../../../tests/ssa/cas-counter-termination/Client.lean
