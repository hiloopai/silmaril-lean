# Which stop guarantees survive open refinement?

**Fixed stop guarantees transfer on the no-fault domain. Growth of an
indexed stop post alone does not suffice, even under five-clause equality.**
The order preserves what the principal can leave. It can hide how many
names are known when the principal stops.

[**Neel Krishnaswami**][credit], *ssa-v2*, revision
`5f29657e4c03b9bd407e591ba9a912bad3c82c35`,
`notes/concurrent/invariant-safety.md` §§1.1, 4 (H3, O2), 5 and
`notes/concurrent/refinement.md` §4.11. In
`lean/SSA/SC/Thread/PoolValidLe.lean`, Krishnaswami's H3 obtains the lower
stop guarantee from nodewise safety. Section 5 leaves its transport after
the domain change open. The results here are independent Silmaril proofs
on his [released pool and run predicates](../krishnaswami-validity.md).
They use the [no-fault order](no-fault.md) and the [comparison of three
stop tests](run-validity-bridge.md). The latter changes how a *single*
tree is tested. Here the tree changes.

## Proof index

Write `c ≤ d` at `s, p, Sp`. Both programs use the same stop predicate
to select eligible run tokens. Open `SSA.Refinement.StopTransfer`.

| [Public theorem][api] | Conclusion and hypotheses |
|---|---|
| `match_stop` | Coverage alone matches any actual principal stop of `c` by one of `d` with the identical part and token formula. The observer and thread id may change. |
| `deposits_mono`, `deposits_eq` | Under finite refinement the set of possible parts grows. Under no-fault equality the sets coincide, even for indexed `Sp`. |
| `fixed_iff`, `fixed_stops_down`, `fixed_down` | For fixed `Sp = Q`, the stop obligation is exactly inclusion of [possible deposits][defs] in `Q`. It transfers down any `NoFault.Order`. With a fixed return post the whole `Pool.ValidRuns` triple transfers. No W1 or exact token hypothesis. |
| `stops_iff`, `stops_down` | Under W1 and `Reflects s Sp`, each possible deposit need only pass at every index above some finite set. This characterizes the stop obligation and transfers it down the order. |
| `valid_down`, `valid_iff` | Add `Outbox.Independent s Post` for Krishnaswami's live-node triple. The [bridge](run-validity-bridge.md) gives the historical and outbox readings under W1. |

[Reflection][defs] means that if a part `r` passes at all indices above
some finite set, it passes at every index containing `s ∪ supp r`.
For a monotone post this is equivalent to independence of extra names
(`reflects_iff_of_monotone`). W1 says the support of a product is the
union of its factors' supports. It ensures a live part's support is
known. Reflection suffices uniformly. An individual program can satisfy
a post that fails reflection on other parts.

The [three-thread example](intermediate-fault.md) shows what a newly
possible deposit can do. An unchanged receiver can fault after joining
the replaced child, even though the observations of the original pool
are still included.

## How a detached stop becomes observable

The [replay][replay] gives the principal an id fresh for a whole finite
prefix. The observer keeps the old run token and holds the new handle.
This keeps the old table and the machine state available to every
original step and move. Only the new id is added to the start's knowledge.
The new stop deposits its part in a separate table entry, so a join can
record it before it is mixed with other resources.

The [observer][probe] cannot perform a stop of the new id itself.
[Tracing back the join][origin] in any matching run gives an actual
principal stop above, even if other threads remain. Fault freedom below
lets a live stop take its step. Neither fairness nor termination of the
pool is required. The theorem does not match entire histories, the
original observer, or the knowledge at the two stops.

## The limit for growing posts

In the [checked example][examples] the initial names are `{0, 1}`. The
post asks for the empty part and at least three known names. One tree
stops immediately. The other creates and destroys an empty lock first.
Krishnaswami's newlock–destroy law supplies the four observations under
a wider predicate. Neither tree can show joint deadlock.

`both_deposit` identifies both sets of deposits with `{emp}`.
`witness` executes a detached stop at the initial index. The delayed
stop knows an extra name. `source_gap` separates the live triples,
and `counted_gap` also separates the outbox and history tests. The
return post is constant, the world satisfies W1, and the stop predicate
is monotone and equivariant. This rules out retaining just the stop
premise of the safety-based H3 after (O2).

## Reproduce

Save the following as `Client.lean`.

```lean
module

import Silmaril.SSA.Refinement.StopTransfer.Examples.Thms

open SSA SSA.Refinement SSA.Refinement.StopTransfer
open Observations.Examples NoFault.Examples Machine.DetCounter SepAlg
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

-- A universal run token does not enforce the fixed stop post.
example : ¬ NoFault.ExactTokens anyPart (fun _ => {emp}) ∅ :=
  fun hx => stop_gap.2.2 (NoFault.Domain.stops_of_exact stop_gap.1 hx)

-- Yet *every* fixed triple transfers here, including for that token.
example {c d : Program} {P : Set (PUnit × Part ℕ World PUnit)}
    (h : NoFault.LeS (mach ℕ) anyPart (fun _ => {emp}) ∅ c d owned)
    (v : Pool.ValidRuns (mach ℕ) anyPart (fun _ => P) (fun _ => {emp}) ∅ d owned) :
    Pool.ValidRuns (mach ℕ) anyPart (fun _ => P) (fun _ => {emp}) ∅ c owned :=
  fixed_down h v

-- Equality preserves the deposit even when the indexed triple fails.
example : emp ∈ deposits (mach ℕ) sem Examples.counted {0, 1} Examples.delayed emp := by
  rw [Examples.both_deposit.2]
  exact Set.mem_singleton _

#print axioms match_stop
#print axioms fixed_down
#print axioms valid_down
#print axioms Examples.source_gap
```

```sh
topic=Silmaril.SSA.Refinement.StopTransfer
make check CHECK_TARGETS="+$topic.Thms +$topic.Examples.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
lake env leanchecker --fresh "$topic.Examples.Thms"
```

The example header imports the general theorems. The four axiom queries
each report only `propext`, `Classical.choice` and `Quot.sound`.

[credit]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/Refinement/StopTransfer/Thms.lean
[defs]: ../../../../Silmaril/SSA/Refinement/StopTransfer/Defs.lean
[examples]: ../../../../Silmaril/SSA/Refinement/StopTransfer/Examples/Thms.lean
[probe]: ../../../../Silmaril/Proofs/SSA/Refinement/StopTransfer/Probe.lean
[replay]: ../../../../Silmaril/Proofs/SSA/Refinement/StopTransfer/Replay.lean
[origin]: ../../../../Silmaril/Proofs/SSA/Refinement/StopTransfer/Origin.lean
