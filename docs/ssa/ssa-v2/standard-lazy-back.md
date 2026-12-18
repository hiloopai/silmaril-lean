# Backward simulation on the standard SC heap

[Neel Krishnaswami][notice] defines the standard sequentially consistent
machine, formula semantics and lazy observers in *ssa-v2*. His
[backward simulation][back] (S6, §4.15 of `notes/concurrent/refinement.md`,
revision `292a0645`) transfers infinitely marked runs. Silmaril adds
the heap argument and the two applications below independently.

```lean
module
import Silmaril.SSA.StandardLazyBack.Thms

open SSA.StandardLazyBack

#check ownAct_of_local
#check backHyp
#check Quiet.transfer
#check Learned.separation
#check Learned.single
```

## Applying the standard model

Use [`Heap.Thms`][heap] on its own for the model hypotheses. For any
infinite atom type with decidable equality, take `(Std.modelD16 A).Mt`,
`Std.Fml.sem` and ownership `Heap.dom`. Supply `E.Named G` and
equivariance of the result map `fz : Z → Y`. Then `backHyp` gives all
16 fields of `SSA.V292a0645.SC.Pool.BackHyp`. This leaves the run,
reachable-state and initial-state premises of `back_inf` to the caller.
The same model laws support [finite reachability of a bottom thread
in the liberal observer](lazy-reach.md) at the later counting interface.
See [which lock cells the lazy observer shows as held](krishnaswami-free-shown.md)
for the same model hypotheses with the revised observation.

The key field is `ownAct`. If an action takes heap `w` to `w'` with
binders `B`, then `w'.dom ⊆ w.dom ∪ B`. A name occurring as a *value*
need not be an owned address. [The proof][heap-proof] works for any
local action on this heap. Suppose an address outside `w.dom ∪ B`
appears in `w'.dom`. Put a singleton cell there as a frame. It joins
the input. Freshen the binders away from the action, input and frame
while fixing the support of the output pair outside `B`, including
that address. This represents the same restricted outcome.
`LocalAct.move` now requires the renamed output to join the frame.
Both own the address, which contradicts disjointness. The original
`ActStep` need not make its binders fresh for the argument.

## A transfer with a specific target

In [`Quiet`][quiet], the [underlying observer][defs] has unit state and
empty resources. Each move is marked and quiet, makes no names and
reports a set `N` of cardinality `k`. The observer is named even with
no permanent names. Both layers start with empty pools, tables and
private sets. There are no waiting names or bindings. The initial
known, permanent and seen sets are all `D = {0}`. Resumption is disabled.

With the outside pool also empty and `k = 1`, reporting `{0}` gives a
marked self-loop. `Quiet.known`, `invariant` and `reachable` supply
knownness, all 50 initial invariant clauses, empty outboxes and action
safety at every reachable state. The action premise holds because
there are no outside threads. The infinitely many marks come from
the observer.

[`Quiet.transfer`][transfer] invokes `back_inf` first. The predicted
list must be empty because both the waiting set and binding history
are empty. `Quiet.related` supplies `LzBackT` at that list for the
concrete liberal start `(D, empty, base)`. The universal conclusion
therefore yields `Inf` at that very start. This example establishes
no general existence of related targets.

## When learning names changes the run

Fix `k = 2` and keep the underlying observer and start the same across
the three wrappers. [`Learned.separation`][learned] works for **any
fitting outside pool** at this observer state.

| Lazy observer | Can it report `{0,1}` forever? |
| --- | --- |
| Historical `Env.lazyOf` at `4648594c` | Yes. The first move adds 1 to the outside known set. |
| [Stop check alone][stop] | Yes. Every move used is quiet. |
| Both guards at `292a0645` | No. There is no observer move of either mark at any reachable state. |

`Env.Named` requires made names to be learned. It does not bound the
whole learned set by the support of the successor or label. A quiet
inherited move adds nothing to `seen` here, so the new guard would
require two distinct keys in `{0}`. [The exclusion proof][blocked]
also rules out moves of the empty inner pools, publication, resumption
and late binding. Outside pool steps leave the observer state unchanged.

`Learned.starts`, `fits` and `single` give the separation with one
thread at 0 for any tree, even a returning one. With an empty outside
pool, all the other premises of the guarded `back_inf` still hold for
`k = 2`. Only the historical and stop-only systems have the required
marked run. This comparison changes the wrapper around a fixed
observer. It does **not** refute `Unif` or S6, or establish a
difference in autonomous pool divergence.

For a different stop condition on the **liberal** observer, see
[the counterexample to the unguarded liberal join](liberal-join-counterexample.md).

For the opposite direction, see the [split forward relation](krishnaswami-split-s3.md)
and its standard-heap examples with repeated stand-ins.

The [loop re-entry example](comparisons/stage-link.md) uses this heap
instance after a feedback result is collected. The re-entry theorem
requires separation of both active and returned thread IDs.

## Reproduce

The [clients][clients] include a heterogeneous result map, the concrete
target, the first and repeated historical marks and an actual pool
return followed by exclusion of all observer moves. The [audit][audit]
checks the call to `back_inf`, module ownership and the transitive
axioms of the library and clients, including private proofs.

```bash
set -eu
m=Silmaril.SSA.StandardLazyBack.Thms
t=tests/ssa/standard-lazy-back
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
(
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' EXIT
  mkdir -p "$tmp/$t"
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  lake env lean -DautoImplicit=false -DwarningAsError=true -o "$tmp/$t/Clients.olean" "$t/Clients.lean"
  lake env lean -DautoImplicit=false -DwarningAsError=true "$t/Audit.lean"
  lake env leanchecker --fresh 'tests.ssa.«standard-lazy-back».Clients'
)
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[back]: krishnaswami-lazy-back-ok.md
[heap]: ../../../Silmaril/SSA/StandardLazyBack/Heap/Thms.lean
[heap-proof]: ../../../Silmaril/Proofs/SSA/StandardLazyBack/Heap.lean
[quiet]: ../../../Silmaril/SSA/StandardLazyBack/Quiet/Thms.lean
[defs]: ../../../Silmaril/SSA/StandardLazyBack/Quiet/Defs.lean
[transfer]: ../../../Silmaril/Proofs/SSA/StandardLazyBack/Quiet.lean
[stop]: lazy-stop-origin.md
[learned]: ../../../Silmaril/SSA/StandardLazyBack/Learned/Thms.lean
[blocked]: ../../../Silmaril/Proofs/SSA/StandardLazyBack/Learned.lean
[clients]: ../../../tests/ssa/standard-lazy-back/Clients.lean
[audit]: ../../../tests/ssa/standard-lazy-back/Audit.lean
