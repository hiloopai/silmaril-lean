# Does unrestricted uniformity hold in every SC model?

**No. A progressing history model refutes both five-observation
versions of the law.** Even a constant map that forgets at most
one name per entry can change whether a loop admits infinitely
many marked observer moves. The name-preserving law holds in the
same model. The standard heap has different resources and remains
outside this counterexample.

[**Neel Krishnaswami**][notice] proposes an argument for the
unrestricted law in *ssa-v2*, `notes/concurrent/refinement.md`,
“`Unif` at the pool”, lines 3529–3697 at
`8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
He explicitly leaves two steps unchecked. These independent proofs
apply his [label rules][rules] to Silmaril's existing
[history model and closed programs][prior]. They also exhibit a failure
of frame compatibility when a private name is replaced in one part.

## Which proposition fails?

In [`SSA.Refinement.Uniform.HistoryRuns`][api], the following
equalities are all at the same [machine][machine].

| Equality | Body triples | Observations | Lean refutation |
| --- | --- | --- | --- |
| `Labels.equality` | Safety (S) | Four | Earlier `Labels.notUnif` |
| `stageOne` | Safety (S) | Five, including joint deadlock | `not_unif_stageOne` |
| `onRuns` | Validity on runs (R) | The same five | `not_unif` |

The [two aliases][defs] use `SSA.PoolOrders.SC.EqSem.pool`
and `SSA.SC.EqSemRuns.pool`. In the [earlier naming][names],
the first of these is `SSA.Designated.SC.EqSem.poolR`.
The ordinary `pool` in that older namespace is the four-test version.

The [original safety interface][s] and the [interface on runs][r]
quantify over nominal input, output and exit types, supported
invariants and exit post, supported bodies and a supported map.
Both require a round equation at every supported entry.
Stage one requires invariant transport at every admitted part.
The second stage requires it only where the part admits a start.
Both versions of `Unif` allow all such maps. `UnifN` adds name
retention. Krishnaswami proved [the guarded law][guarded].

### A single map and two closed labels suffice

The counter invariant admits an exclusive writer at any count
and arbitrary thread tokens. Its name-valued input is unrestricted.
The map takes every integer key to unit. It transports the invariant
even at parts without a start. The closed environment has empty
support. For every obligation token, the source postcondition
is exactly `entries ℤ`.

- `square_safe` combines the typed safety facts from
  `Labels.roundEq` with `Labels.roundRuns`. The latter checks all
  five observations. `square_runs` transports both safety triples
  to validity on runs using the growing postcondition.
- `not_feedback_safe` and `not_feedback_runs` use the same fitting
  entry with key 0, known set `{0}` and a named [observer][observer].
  The linked loop can sustain infinitely many marks. The keyless
  loop can reach every finite checkpoint, but its choices must
  descend a well-founded rank to pass consecutive checks forever.
- [The proof][proof] applies each label rule to the same pure
  erasure and valid bodies. `not_unifOn_stageOne` and `not_unifOn`
  rule out any guard `P` accepting `P ∅ (entries ℤ) erase`.
  `not_unif_one_name` tests the guard bounding the image by one
  value and the number of forgotten names by one per entry.
  The fiber at unit and the initial part contains every integer.

The model satisfies W1, equivariance, no invention, locality,
precision of thread assertions and I0, including typed ghost
actions. I0 excludes defined empty outcome sets. The example
needs neither a stuck base action nor a fairness hypothesis.

## Where substituting a fresh name changes a frame

In step (NI)(a), lines 3642–3649, the proposed argument replaces
a secret name inside a later round’s part while holding the earlier
round fixed. [The frame calculation][frame] isolates a problem
with doing this for arbitrary resource algebras.

`link_outcome` checks that the allocation action can put its input
name into a newly issued ticket. Give ticket 0 key 1 and ticket 1
key 2. The reader's prefix controls which links the resource
algebra checks. `link_fits` proves the following for **any**
distinct keys and any replacement.

| Reader checks | Ticket 1 points to key 1 | Ticket 1 points to a fresh key 3 |
| --- | --- | --- |
| Ticket 0 only | Fits | Fits |
| Tickets 0 and 1 | Fits | Does not fit |

The changed name occurs in the contents of ticket 1. Its key
stays 2. Locality of an action beside a frame that fits at the
time of the action allows this dependence on a later reader.
The table illustrates the unchecked substitution step. The
loop refutation uses the full infinite-run proof, independently
of the two-ticket calculation.

## Limits

`infinite_choices` proves that a keyless allocation has infinitely
many distinct **nominal** outcomes. Different ranks remain distinct
even after renaming the bound key. By contrast the [standard
machine][standard] has finite nominal outcome sets. Its heap
also compares domains for disjointness. The result settles the
all-model claim only. It leaves the standard-heap semantic claim,
the separate lock step (NI)(b), and derivability of a round
equation under particular axioms untouched. The counterexample's
map is pure. It does not change the part as in the
[effectful store conjecture][store].

## Reproduce

```lean
module

import Silmaril.SSA.Refinement.Uniform.HistoryRuns.Thms

namespace SSA.Refinement.Uniform
open HistoryRuns

example : (SC.EqSemRuns.pool thr equivariant noInvent w1 localAct).UnifN ∧
    ¬ (SC.EqSemRuns.pool thr equivariant noInvent w1 localAct).Unif :=
  ⟨SC.EqSemRuns.pool_unifN thr equivariant noInvent w1 localAct, not_unif⟩

example : ¬ stageOne.Unif := not_unif_stageOne

end SSA.Refinement.Uniform
```

The [client][client] also negates the universal assertion over
progressing models with precise assertions at integer atoms.

```sh
m=Silmaril.SSA.Refinement.Uniform.HistoryRuns.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/uniform-history/HistoryRuns.lean
lake env leanchecker --fresh "$m"
make check CHECK_TARGETS="+$m"
node tests/ssa/krishnaswami/check_docs.cjs
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[rules]: krishnaswami-fix-unif-runs.md
[prior]: outer-uniformity.md
[api]: ../../../../Silmaril/SSA/Refinement/Uniform/HistoryRuns/Thms.lean
[defs]: ../../../../Silmaril/SSA/Refinement/Uniform/HistoryRuns/Defs.lean
[machine]: ../../../../Silmaril/SSA/Refinement/Uniform/Model/Thms.lean
[names]: ../krishnaswami-pool-orders.md
[s]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/EqUnif/Defs.lean
[r]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Conc/EqUnifRuns/Defs.lean
[guarded]: ../../../../Silmaril/SSA/KrishnaswamiFixUnifRuns/Thread/PoolUnifEqRuns/Thms.lean
[observer]: ../../../../Silmaril/SSA/Refinement/Uniform/Observer/Thms.lean
[proof]: ../../../../Silmaril/Proofs/SSA/Refinement/Uniform/HistoryRuns/Rules.lean
[frame]: ../../../../Silmaril/Proofs/SSA/Refinement/Uniform/HistoryRuns/Frame.lean
[standard]: ../../../../Silmaril/SSA/Refinement/UniformSwap/Choices/Thms.lean
[store]: loop-divergence.md
[client]: ../../../../tests/ssa/uniform-history/HistoryRuns.lean
