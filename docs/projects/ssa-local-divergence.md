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

## Verification

```sh
make check CHECK_TARGETS=+Silmaril.SSA.LocalDivergence.Thms
git ls-files 'Silmaril/SSA/LocalDivergence/*.lean' 'Silmaril/Proofs/SSA/LocalDivergence/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -I% env SILMARIL_REPLAY_MODULE=% lean tools/compiler-explorer/Replay.lean
```

After importing the header use `#print axioms SSA.LocalDivergence.divAt`.
