# When can a marked SC run leave the lazy observer?

[Neel Krishnaswami][notice] proves that **one list of future name
bindings works for every related target**. He then constructs a
related target from explicit conditions at the first state. These are
two steps in the proof of loop uniformity in *ssa-v2*,
`notes/concurrent/refinement.md` §4.15. **Full uniformity remains
open at these revisions.**

Use [`Silmaril.SSA.KrishnaswamiCurrent.Thms`][current] for the
current collection. For a reproducible import choose either edition.

| Permanent import | New author results |
| --- | --- |
| [`Silmaril.SSA.Krishnaswami292a0645.Thms`][guard] | [Guarded observer and backward simulation](krishnaswami-lazy-back-ok.md) under `SSA.V292a0645.SC.Pool`. |
| [`Silmaril.SSA.Krishnaswami2e3b0cdc.Thms`][entry] | [First state and steps before resumption](krishnaswami-lazy-back-start.md) under `SSA.V2e3b0cdc.SC.Pool`, using the guarded observer. |

Both retain the [earlier imports and scheduler guarantees](krishnaswami-4648594c.md#two-routes-from-an-equation-to-both-schedulers).
The 113 rules and the hypotheses of standard SC and non-atomic RA
soundness are unchanged. In particular, the theorem allowing
`fixUnif` at `false` still needs full `Unif` if the rule is enabled
at `true`.

## The backward direction (S6)

Start with a run beside the guarded lazy observer with infinitely
many marked moves. Both theorems assume the model and observer
laws in `BackHyp`, an empty pool outbox and safe actions on each
thread’s own part at **every reachable state**.

- At `292a0645`, supply `Known` and the initial invariant with empty
  history. `back_inf` finds a list `bs` satisfying `PrAt`. Every
  target in `LzBackT` for that list has an infinite marked run beside
  the liberal observer. The proof matches a source transition with
  a finite target path and preserves progress on marked moves.
- At `2e3b0cdc`, supply `BackStart` at the first state, after the
  continuation has taken a result. `BackStart.inv` gives the
  invariant. With an empty outbox, `BackStart.target` constructs a
  target for **any** list satisfying `PrAt`. `back_inf_start` gives
  a list, a fitting and known target, and its infinite marked run.

If `U` is the set of second components of the pairs in `bs`, the
target knows `D ∪ U`. Its unused stand-ins are exactly
`x.env.free ∪ (U \ D)`. The hypotheses allow `x.seen` to be smaller
than `D`. The target relation includes `Fits`. The conclusion makes
no claim of `Start` for a new round or of a one-to-one correspondence
between the positions of marked moves.

For the **standard SC heap**, also import
[`Silmaril.SSA.StandardLazyBack.Heap.Thms`](standard-lazy-back.md#applying-the-standard-model).
Silmaril’s `SSA.StandardLazyBack.backHyp` discharges all 16 fields
of `BackHyp` with ownership `Heap.dom` given `E.Named G` and an
equivariant result map. It uses locality to show that any address
newly owned by an action must be among the binders of the action.

Silmaril’s [single-import example][client] combines `back_inf` with
`BackStart.inv` and `BackStart.target`
to obtain existence and the universal guarantee **at the same list**,
using the target relation from `4648594c`. This relation agrees
definitionally with the one at `292a0645`. The source observer has
changed. The earlier [prediction proof](lazy-prophecy.md) and
[initial target construction](lazy-target.md) are independent results
with their own entry conditions.

## Where the guards matter

The rest layer checks that announced names belong to the next
state’s `seen` and that a stop payload contains no token at a current
private key. Krishnaswami’s reading at `d5d5053` assigns both
obligations to **S3**, the construction of a lazy run. **S5** goes
in the other direction and can discard the two hypotheses.

Silmaril [characterizes the change to rest moves](krishnaswami-lazy-back-ok.md#which-observer-moves-survive)
and [proves preservation for the stop check alone](lazy-stop-origin.md)
from fitting lazy starts in the standard model.

The [learned-name example](standard-lazy-back.md#when-learning-names-changes-the-run)
starts with `seen = {0}`. A named observer can repeatedly announce
`{0, 1}` on marked quiet moves. With both guards, **no observer
move is possible at any reachable state**, even for a fitting
one-thread start. This rules out transferring the run unchanged
between the wrappers. It does not refute standard uniformity.
Krishnaswami’s proposal to tighten announcements changes the
underlying observer and needs simulations in both directions,
including fresh renamings on the way back.

## Remaining obligations at 2e3b0cdc

| Part of §4.15 | What still has to be shown |
| --- | --- |
| Partial equivariance (PE), S3 and its invariant S4 | Rename the observer and initial table while keeping the pool fixed under the separation condition. Construct a confined lazy run meeting both guards. The [prefix and finite-departure results](krishnaswami-1eb1e67f.md#what-f0-proves-about-uniformity) cover different parts of this argument. |
| Forward direction S5 | `lazy_pre_step` and `lazy_pre_move` handle transitions before resumption. `LzThr.cont_start` describes the continuation. The second half, merging the liberal observer’s threads into the pool up to renaming, is **only a proposition** (`LibJoinOk`). It requires preservation of steps, marks and a thread at bottom. |
| Successive rounds | Derive the 24 fields of `BackStart` at the actual boundary and establish the reachable-state hypotheses. Assemble the infinite sequence of rounds and prove autonomous divergence (`divAt`). |

## Declaration coverage

The [revision table][pins] records the Lean and manuscript trees.
`f132d996` adds the old-thread table and outbox condition to the
notes at the previous Lean tree. `d5d5053` describes the first
state and revises S3 and S5 before the second Lean change.

| Source | Modules | Distinct public names with source locations | Definition values | Public theorem headers in the cumulative import |
| --- | ---: | ---: | ---: | ---: |
| `292a0645` | 953 | 20,905 | 3,308 | 3,263 in 111 families |
| `2e3b0cdc` | 956 | 20,959 | 3,309 | 3,268 in 113 families |

At `292a0645`, 73 names are new, eight declarations change and
five earlier spellings leave the source inventory. Silmaril retains
those five in the earlier imports. Another 69 declarations depend
on changed ones, including eleven in three unchanged files.
At `2e3b0cdc`, the 54 additions comprise six theorems, three
structures with their constructors and 41 projections, and one
proposition definition. See the [guarded observer](pool-lazy-back-ok-names.tsv)
and [entry](pool-lazy-back-start-names.tsv) name tables for the
individual public owners and generated names.

The [cumulative checker][audit] compares translated types, values
and constructor data, including 228 generated rule declarations
and 415 further dependencies at each revision. It checks all
occurrences of repeated names. It does not compare proof scripts or
elaborator behavior. See its [limits][limits] for the treatment of
external constants and unreferenced generated names. The transitive
axiom audit and kernel replay check the proofs separately.

A [negative control][negative] substitutes the older `Env.rest` at
`292a0645`. Its type still matches. The checker rejects its value,
the value of `Env.lazy` and four theorem statements.

```bash
m=Silmaril.SSA.KrishnaswamiCurrent.Thms
lake build --wfail "+$m"
lake env lean -DwarningAsError=true -DautoImplicit=false tests/ssa/cumulative/LazyStart.lean
for pin in 292a0645 2e3b0cdc; do
  lake env lean --run tests/ssa/cumulative/Closure.lean "joint-$pin"
done
lake env leanchecker --fresh "$m"
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[current]: ../../../Silmaril/SSA/KrishnaswamiCurrent/Thms.lean
[guard]: ../../../Silmaril/SSA/Krishnaswami292a0645/Thms.lean
[entry]: ../../../Silmaril/SSA/Krishnaswami2e3b0cdc/Thms.lean
[client]: ../../../tests/ssa/cumulative/LazyStart.lean
[pins]: ../../../tests/ssa/cumulative/backward-pins.tsv
[audit]: ../../../tests/ssa/cumulative/README.md
[limits]: ../../../tests/ssa/cumulative/README.md#limits
[negative]: ../../../tests/ssa/cumulative/README.md#does-the-older-rest-observer-satisfy-the-new-interface
