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

## A single boundary after the last move

Import [Stationary.Thms](../../Silmaril/SSA/LocalDivergence/Stationary/Thms.lean).
Suppose the projected body of the source is below the target body
at every admissible entry, with the machine and invariant assumptions
of `Pool.UnifHyp`. Start the loops beside a named environment at the
same known names, owned part, table, thread id and optional run
formula. Suppose the source shows `DivAt` at a specified state `q′`
and the target fails to show it there.

`reachable_separation` produces **one** source configuration at `q′`,
reachable with the original id at a loop entry in the invariant.
`Separation` records the entry, goodness and knowledge, a stationary
source divergence and failure of the target even when permitted
further moves back to `q′`. Only the tree of that id changes on the
target side. The other threads, lock resources, run tokens, outbox
and owned parts stay fixed. The comparison is in this reached
**source** context. There is no claim that the original target
reaches it.

For this very context, `stationary_cuts` proves divergence of every
target approximation ending at bottom, independently of whether the
uncut target diverges. It uses `cut_order`, the forward full order
for the approximations. Under all-actions locality, `autonomous_cuts`
shows that a separation must distinguish the uncut target from
**all** these approximations without any environment moves or
dependence on the frame. The quantifier over approximations is inside
the choice of reached configuration. The hypotheses impose no
retention condition on the map or symmetry condition on the invariant.

The proof follows the source prefix, unfolding a finite number of
rounds only when necessary for the scheduled thread. The public
`sync_actor` lets a child run while the parent is at a right return.
For the parent, a step excludes bottom, so a finite unfolding exposes
its first node or exit. The target can absorb the entire temporary
source prefix by the projected finite comparison and replacement
inside a pool. After the last move, coinduction either transfers
divergence directly or finds a live return. Children of the original
thread cannot themselves return on the right. This is why switching
that one tree suffices.

The synchronization and switching arguments adapt Krishnaswami's
`lean/SSA/Thread/PoolSync.lean`. The other ingredients are
`PoolLoopCong4.lean`, `PoolReplace.lean` and the
[later finite comparison](ssa-pool-comparison.md#source-correspondence).
The stationary obstruction and the proof retaining reachability on
the source side are new. A cut may reach its artificial bottom, and
the choices witnessing different cuts may conflict. This reduction
alone neither establishes nor refutes unrestricted forward transfer.

## A coherent infinite run under finite branching up to renaming

Import [Orbits.Thms](../../Silmaril/SSA/LocalDivergence/Orbits/Thms.lean).
`transfer_divAt` proves forward transfer under the projected order
and `Pool.UnifHyp` if `FiniteBranching M sem (X ⊕ Z)` holds.
Here `X` is the loop exit type and `Z` the **target** feedback type.
The hypothesis applies only to pool steps. At each good supported
configuration beside a known frame there must be a finite set
representing the possible successor configurations **and updated
known sets** up to finite permutations fixing the old known set.
Thus fresh names can have infinitely many spellings. The size of
the set can grow at every step. Environment moves can branch
arbitrarily. No locality, name retention, invariant symmetry or
quiescence of children is required.

`transfer_div` gives the stationary result inside an arbitrary
good pool. `limit_div` closes the gap between its finite bottom
cuts and the actual target loop. The proof keeps one pool whose
trees have not yet been bound to their continuations. Arbitrarily
large budgets still admit diverging cuts of **that** pool. Safety
allows only the distinguished thread to return a feedback value.
If that thread is at a return, either the actual pool is already
at bottom or a finite number of rounds exposes a node or an exit.
Subtract those rounds from its budget, leaving the other threads
untouched.

Now all cuts match the actual roots. Map their first steps back
through the common pool and rename successors to representatives.
Renaming preserves the frame, the environment state, all previous
names and the relation to the cuts. A finite set cannot be the
union of choices with individually bounded budgets if the available
budgets are unbounded. One actual successor therefore admits
arbitrarily late cuts again. Coinduction constructs a single
stationary divergence. The previous reduction handles the entire
finite prefix, even when other threads can diverge before it ends.

The construction uses `Pool.CutGE` and `Pool.PRel` from
`lean/SSA/Thread/PoolLoopCong.lean` and `PoolRel.lean`.
The limit and transfer proofs are new. The theorem leaves arbitrary
infinite branching modulo fresh renaming open.

## Verification

```sh
make check CHECK_TARGETS=+Silmaril.SSA.LocalDivergence.Orbits.Thms
git ls-files 'Silmaril/SSA/LocalDivergence/*.lean' 'Silmaril/Proofs/SSA/LocalDivergence/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -I% env SILMARIL_REPLAY_MODULE=% lean tools/compiler-explorer/Replay.lean
```

After importing `Orbits.Thms` use `#print axioms SSA.LocalDivergence.divAt` and
`#print axioms SSA.LocalDivergence.transfer_divAt`.
