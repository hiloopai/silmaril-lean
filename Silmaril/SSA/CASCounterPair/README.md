# Can two threads finish Neel Krishnaswami’s CAS increment on the same cell?

**Yes.** On the release/acquire (RA) and strong sequentially consistent
(SC) pools, the first successful increment returns **0**. The other
retries exactly once and returns **1**. Either thread can go first.
After join the parent returns its own number and the counter holds **2**.

[Neel Krishnaswami][notice] wrote *ssa-v2*, the [increment][source], the
[protocol rules and instance][release] and the RA scheduler. The source
is `lean/SSA/RA/Atomic/{Counter,InstCounter}.lean` and
`notes/concurrent/ra/cas.md` §§1.2, 2.1, 7.3 and 7.5 at
`23870e57b5cdd0dd9ca090d0188d955921877f3e`. The note’s SHA-256 is
`a37689945be93abfde3fc51c62183df9420eef36ae326cfbc5b011b9ad3cdcb1`.
[His counter example][comparison] calls `incr` twice in sequence.
Silmaril proved its [exact four-step result][sequential] separately.
The fork/join client, ownership derivation and execution proofs here
are new. Both calls use Krishnaswami’s unchanged `Atomic.incr`.

## What is shared?

The [client](Defs.lean) allocates once, at zero, **before** fork.
The parent and the joinable child both call `incr l`. In
`Atomic.CASUse`, the per-increment resource is `emp`. The
[protocol proof][ownership] splits the counter token into two positive
halves, gives one to the child and frames the handle around the parent’s
increment. The child stops with its half. Join gives the parent both
halves and hence the full token. This proves the resource triple and
fault freedom. Exact results and progress are separate pool theorems.

`program = Tree.forget (client A)` removes the resource annotations.
It keeps every CAS reply. The child drops its **completed increment’s**
result when it stops. Join returns unit, so the pair of numbers describes
the two calls at their success continuations. The pool returns one number.

## Where do the calls linearize?

Each successful CAS is the point where its increment takes effect.
Here is the entire schedule with either choice of first writer `F`.
`G` is the other thread. The last two columns give the RA timestamps
at the shared location, relative to the positive allocation time `t`.

| Step | Actor and action | Result | Counter | F’s offset | G’s offset |
| --- | --- | --- | --- | --- | --- |
| 1 | Parent allocates | Address `l` | 0 | — | — |
| 2 | Parent forks | Handle `a` | 0 | 0 | 0 |
| 3 | F compares 0 and writes 1 | Return 0 | 1 | 1 | 0 |
| 4 | G compares 0 | Mismatch with 1 | 1 | 1 | 1 |
| 5 | G compares 1 and writes 2 | Return 1 | 2 | 1 | 2 |
| 6 | Parent joins | Parent’s saved result | 2 | — | — |

The parent’s final view has offset 2, even if it wrote first. A child
at the stop node is ready to join. A parent at join must wait for the
child to end. There is no separate pool step for stop or for returning
a number.

[Strong SC][strong] compares against the current heap. [RA][outcomes]
allows reads from history. At step 4, G still sees time `t`. The old
0 cannot produce a mismatch with 0, and writing after it would reuse
the occupied slot at `t + 1`. The only mismatch reads 1 and acquires
its publication. At step 5 the older 0 is below G’s view and is no
longer last. The [comparison proof][compare] derives these facts from
the machine. It assumes neither latest-value reads nor full ownership
at each CAS.

## Public API

Import [`Silmaril.SSA.CASCounterPair.Thms`](Thms.lean). The namespace is
`SSA.CASCounterPair`. The [schedule API](Schedule/Thms.lean) uses
[concrete pools, views and histories](Schedule/Defs.lean).

| Declarations | Guarantee |
| --- | --- |
| `shared`, `triple`, `not_faults` | Fractional protocol derivation and closed RA safety. |
| `ra_alloc`, `ra_fork`, `sc_alloc`, `sc_fork` | All legal initial steps, including exactly which names can be chosen. |
| `round`, `distinct`, `scheduled`, `cas_offer` | Unfold the source loop and identify the threads, operands and continuations on the roster. |
| `turn_view`, `ra_turn`, `sc_turn`, `order`, `linearize` | Each CAS reply and the corresponding return or retry of the source loop. |
| `ra_step`, `sc_step`, `ra_three`, `sc_three` | Necessary and sufficient conditions for individual pool steps and the entire three-comparison interval. |
| `ra_tail`, `sc_tail` | Exact remaining steps and possible exits from each phase. The first success fixes the return. |
| `ra_total`, `sc_total` | No reachable fault, deadlock or divergence. |
| `ra_returns_iff`, `sc_returns_iff` | From every input, the set of attainable parent results is exactly {0, 1}. |
| `ra_exitsN_iff`, `sc_exitsN_iff`, `ra_exitsV_iff`, `ra_exits_iff`, `sc_exits_iff` | Exact six-step and uncounted exits. The converse constructs runs for any names and timestamp satisfying the postcondition. |
| `RAOutcome.heap`, `project_iff` | Frame preservation and the exact condition for matching exits on the heap of last values. |

## Domain and progress

Assume an infinite name type with decidable equality. The initial
finite RA memory `m` and view `V` are arbitrary. Both `l` and `a`
must avoid their nominal supports and differ from each other. The
concrete binder still contains both after join. Only `l` gets a new
history, with messages 0, 1, 2 at consecutive times beginning at any
`t > 0`. The joined view is `V.set l (t + 2)`. Strong SC requires
freshness for its initial heap. On `erase m` it can choose names hidden
by erasure or present only in `V`. To match literal names, `project_iff`
requires the binder to avoid both RA supports.

[The progress proof][total] counts **legal pool steps** and excludes
bottom and stuck states. No fairness assumption is needed. The scheduler
has no idle transition, and no other thread can keep taking steps.
The bound is for two calls starting at a fresh zero, one per thread.
It does not cover larger pools, arbitrary histories at the counter,
additional writers, spurious CAS failures, wall-clock time or machine
code. This is an operational linearization for the closed client.

## Reproduce

The [named tests][tests] reach the stale comparison for either winner,
construct both concrete exits in each model, exclude infinite runs and
exhibit an SC binder unavailable to RA.

```sh
lake build --wfail +Silmaril.SSA.CASCounterPair.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/cas-counter-pair/Client.lean
lake env leanchecker --fresh Silmaril.SSA.CASCounterPair.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false --run tests/ssa/krishnaswami/ClosureAudit.lean 0 CASCounterPair
```

The zero counts ported source topics. This independent extension’s
audit checks its library and proof modules and follows private imports.

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[source]: ../KrishnaswamiCASUse/RA/Atomic/Counter/Defs.lean
[release]: ../../../docs/ssa/ssa-v2/krishnaswami-cas-use.md
[comparison]: ../../../docs/ssa/ssa-v2/comparisons/cas-use-23870e57.md
[sequential]: ../CASCounterTermination/README.md
[outcomes]: ../../../docs/ssa/ssa-v2/comparisons/cas-outcomes.md
[strong]: ../MixedSCBounds/Strong/Defs.lean
[ownership]: ../../Proofs/SSA/CASCounterPair/Ownership.lean
[compare]: ../../Proofs/SSA/CASCounterPair/Compare.lean
[total]: ../../Proofs/SSA/CASCounterPair/Total.lean
[tests]: ../../../tests/ssa/cas-counter-pair/Client.lean
