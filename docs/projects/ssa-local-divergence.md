# Autonomous divergence of a concurrent SSA pool

**Neel Krishnaswami** designed the pool calculus and locality condition
in *ssa-v2*. See the [source notice](../../NOTICES/KrishnaswamiSSA/README.md)
for revision `80df7eaef18731316a51ccf036a32b6eb662b033` and attribution.
The characterization and proofs below are new Silmaril work. They use his
I9 (`lean/SSA/Par/Acts.lean`) and the pool with resource ownership
(`lean/SSA/Thread/PoolParts.lean`, `PoolEnv.lean`).

## What must stay fixed on an infinite run?

After the last environment move the configuration and its known names
suffice to determine divergence. Every step may use its own compatible
environment resource, provided its names are already known. The table,
outbox, tokens, resources of the individual threads and their trees all
remain in the configuration. No bound on forks or lock operations is needed.

Import [Silmaril.SSA.LocalDivergence.Thms](../../Silmaril/SSA/LocalDivergence/Thms.lean).
Names below have prefix `SSA.LocalDivergence`.

| Declaration | Contract |
| --- | --- |
| `autonomous` | System on known names and configurations, with no environment moves and the pinned bottom predicate |
| `step` | Replace the frame of a fresh turn, keeping the actor, fresh set, updated known names and exact successor configuration |
| `edge` | Characterize a turn beside the fixed environment by an autonomous step and equality of the environment states |
| `suffix` | Equivalence of the two greatest fixed points for divergence |
| `divAt` | Exact factorization into a finite reach to the specified state and autonomous divergence there |

The hypotheses are W1 (support of a join is the union), locality of
**every** machine action and a good initial pool. For the suffix, the
known names must support the pool and include the names of the frame.
For the prefix use `Pool.Known`, which also requires a named environment.
No fairness, finite branching, equivariance of the machine or name
retention by a feedback map is required.

In a base step the actor is safe at its own part with empty frame.
Locality transports its outcome to the new whole. The two sets of
learned names can differ inside the set already known. At a fork,
freshness for the known names rules out a run token collision even in
the new whole. Goodness propagates along the reconstructed steps.
Coinduction preserves a single divergence witness, including finite
arrival at a thread at bottom.

This result concerns a fixed pool. Changing the frame leaves the
shared table and all earlier children unchanged. Comparing different
pools produced by [projected feedback rounds](ssa-pool-comparison.md)
requires a separate argument. The [local example](ssa-local-pool-uniformity.md)
separates infinitely many marked moves and gives equal divergence there.

## Names on the interface between rounds

Distinguish the names reserved against allocation from a support of
the configuration. A known atom may have ceased to occur in the pool
while remaining in the environment. Can a loop whose entry still
remembers it transmit it to the environment?

Suppose `Pool.UnifHyp` and the forward projected one-round order hold
as in the [finite comparison](ssa-pool-comparison.md). At a supported
entry in the source invariant, reserve a finite set `R` of already
known names. Assume the initial table, thread id, projected
input, parameters, owned part and optional run formula are
supported away from `R`. The source input and the environment may
mention these names. Then on **every** finite prefix of the source
loop, a first mention in a label cannot be an output. In particular
a quiet change to a frame containing a reserved name does not let
the loop transmit it. This also applies at any finite time on an
infinite execution. It needs no bound on iterations or surviving children.

| Declaration | Contract |
| --- | --- |
| `step_support` | A good pool supported by `K` takes a fresh step allocating `B`. Its successor is supported by `K ∪ B`, independently of the support of the frame. |
| `first_output` | After a history of labels disjoint from `R`, the next label's `given` is disjoint from `R`. Only the target pool needs initial support away from `R`. |
| `only_inputs` | If every label's `names \ given` avoids `R`, all its names avoid `R`. |
| `loop_disclosure` | Instantiate `only_inputs` at the two loops using the forward order on their projected rounds. |

These new results use W1, persistence and no invention. The first
output test needs only finite coverage inclusion and target safety.
The observer remembers the last label and disallows further moves
after any mention of a reserved atom. It is named because these atoms
were reserved at the start. On the target, freshness prevents their
allocation. Internal lock and thread operations only rearrange resources
already in the pool. Krishnaswami's bound for a thread acting beside
another pool excludes invention at base actions. See
`lean/SSA/Thread/PoolNom.lean` and `PoolNomBeside.lean`.
The proof uses the public [finite history judgment](../../Silmaril/SSA/PoolTraces/History/Thms.lean)
and [round comparison](ssa-pool-comparison.md#source-correspondence),
including the latter's attribution to Krishnaswami and Claude Fable 5.2.

This excludes a first disclosure by a result, join, acquire or destroy
when the atom was initially absent from the target table. It allows a
name to remain in an earlier thread's frame. It does not exclude an
atom delivered by an earlier release, or one already in a free lock
or stopped thread in the initial table. It constrains individual
histories and does not construct an infinite target history.

## Verification

```sh
make check CHECK_TARGETS=+Silmaril.SSA.LocalDivergence.Thms
git ls-files 'Silmaril/SSA/LocalDivergence/*.lean' 'Silmaril/Proofs/SSA/LocalDivergence/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -I% env SILMARIL_REPLAY_MODULE=% lean tools/compiler-explorer/Replay.lean
```

After importing the header use `#print axioms SSA.LocalDivergence.divAt` and
`#print axioms SSA.LocalDivergence.loop_disclosure`.
