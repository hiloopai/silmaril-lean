# Concurrent SSA pools and traces

**Neel Krishnaswami** designed the model and wrote the underlying definitions
and proofs in *ssa-v2*, revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md). The
`notes/concurrent/` Git tree is `453f92403bc3f1de55df6dc5fac2be2c390e7d80`.
The following Lean developments are new Silmaril proofs of results described
there. They reuse the original nominal action, resource algebra, pool rules,
systems and observations.

Import [`Silmaril.SSA.PoolTraces.Thms`](../../../Silmaril/SSA/PoolTraces/Thms.lean).
The namespace is `SSA.Pool.PoolTraces`.

For the later refinement notes, see [local faults and enabled pool
steps](../ssa-v2/comparisons/localoutcomes.md). An open system can still
move while all of its threads wait.

## Named words

This corresponds to `model.md` §5.10 and `lean.md` §4 item 10 and §7 item 2.

| Declaration | Meaning |
| --- | --- |
| `Letter`, `Tail`, `Read`, `along` | One named move template per position. A finite word ends at an empty cursor. An infinite word has a finite prefix and an infinite sequence of marked letters separated by finite words. |
| `consumes`, `named` | Every move advances the cursor. The tester preserves the source's rules for support, freshness and the names that can pass from the pool to its environment. |
| `ends_iff`, `covers_iff`, `divAt_iff`, `infs_iff` | Each observation beside a named environment has a word witness and conversely. |
| `shows_iff`, `le_iff`, `equiv_iff` | Testing all words suffices for the original inclusion, refinement and equivalence. The last two retain both safety obligations. The empty stop postcondition gives `Pool.Le` and `Pool.Equiv`. |

A literal choice of fresh atoms need not be invariant under permutations
fixing the initial names. Each letter therefore permits renaming its source,
destination, label and both name sets **together**, fixing the initial names.
Consecutive moves must agree on their shared state. The cursor remembers
the unread templates without making their future atoms available to the pool.
The result concerns these equivariant tests. It does not require a single
global permutation of an infinite sequence or assert completeness of tests
that fix the spellings of all future atoms.

An end observes the exact final pool and environment state. Finite coverage
observes just the latter. Divergence there requires a pool-only infinite run
or a thread at bottom. Infinite coverage requires a single run with infinitely
many marked moves. In the proof, choice selects successive finite segments
from the productive witness of `Sys.Inf`. No compactness or finite branching
is assumed.

## Exact finite traces and the limit for infinite traces

Import [`History.Thms`](../../../Silmaril/SSA/PoolTraces/History/Thms.lean)
for the stronger characterization of §5.10. The declarations are in
`SSA.Pool.PoolTraces.History`.

* `Event` records the two states, made names, move label and mark. The states
  determine the two parts. The auxiliary set of learned names stays internal
  to the move. `Along` interleaves pool steps with the given chronological
  list of events. `reach_iff` relates it to ordinary finite reachability.
* `shows_iff`, `le_iff` and `equiv_iff` allow **literal equality** of the
  entire finite history in termination, coverage and divergence tests.
  Infinite coverage still uses named words. The proof adds a log to the
  observer. The log records only past events, so the support condition
  on a named observer continues to hold.

Krishnaswami's `lean.md` §4 item 10 describes a trace as an environment
with one move from each state. A new counterexample shows why fixing all
the future names of such a path changes the infinite comparison. Import
[`Names.Thms`](../../../Silmaril/SSA/PoolTraces/Names/Thms.lean).
The declarations below are in `SSA.Pool.PoolTraces.Names`.

1. `equivalent` instantiates Krishnaswami's `EquivS.newlock_destroy`
   (`equations.md` §4.12, L2). One program returns immediately. The other
   first creates and destroys a lock that protects the empty part.
2. Both start with thread 0 and no other known name. The environment takes
   the result and repeatedly creates and destroys locks. `start` and
   `initialFit` check the starting conditions. `unique` and `admissible`
   show that fixing the lock sequence to 1, 2, 3, … gives a single path
   of this named environment. `not_named` shows the fixed path itself
   violates equivariance under the swap of 1 and 2.
3. `plain_covers` constructs one run with infinitely many creations.
   `reserve_fails` proves that the other program must first choose a
   positive atom that stays known after destruction. The sequence cannot
   reach the creation at that index. `heap_counterexample` proves all
   three claims on Krishnaswami's heap machine without hypotheses.

This corrects the literal infinite reading of the trace claim at countably
many atoms. It uses the source's unchanged rules for names, locks and
infinite marked runs.

## Two synchronizing runs

This corresponds to `theorems.md` §6.2 E (P2) and `proofs-pools.md` (P2).
The source's `Thread/PoolSide`, `PoolBeside` and `PoolSync` provide the
one-sided decomposition and step laws.

* `align` constructs both local resource products from a fitting `Pool.Split`
  whose live and outbox ids are known. Each local pool sees the shared table.
  Its peer contributes resources with the table removed.
* `paired` is defined on the local states alone. A scheduled peer performs a
  genuine `Step` and generates the other peer's matching `BStep` and `Move`.
  An external move has one label, mark and pair of name sets. Taking a result
  from one outbox appears quiet to the peer.
* `split_run` constructs both readings of a given state sequence.
  `acting_views`, `external_views` and `local_runs` establish their two
  projections into `Pool.W3`. `merge_run` reassembles a synchronized pair.
  The proofs preserve the whole schedule, including false marks. Pad a finite
  schedule with idle ticks. `div_iff` and `inf_iff` cover the coinductive
  observations directly.
* Splitting uses goodness and (W1). Merging needs neither persistence nor
  (W1) because the pair already witnesses the active step in its actual frame.
  Independent local runs without the synchronization conditions are outside
  this statement.

## Checking

Use the repository's pinned toolchain and dependencies.

```sh
lake build --wfail +Silmaril.SSA.PoolTraces.Thms +Silmaril.SSA.PoolTraces.History.Thms +Silmaril.SSA.PoolTraces.Names.Thms
```

In a file importing the header, use `#print axioms SSA.Pool.PoolTraces.le_iff`
and likewise for `History.le_iff`, `History.equiv_iff`,
`Names.heap_counterexample`, `split_run`, `merge_run` and `local_runs`.
