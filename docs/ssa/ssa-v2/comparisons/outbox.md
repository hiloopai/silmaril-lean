# Which return posts survive pool refinement?

[**Neel Krishnaswami**][notice], *ssa-v2*, revision
`a2ebf544f396e3308a97fe978015623e04822480`, asks this in
`notes/concurrent/refinement.md` §§4.5(i), 4.11 and
`notes/concurrent/invariant-safety.md` §§1, 3.2, 4 (H1–H4, N5).
**Fixed return posts transfer down the order.** So do posts insensitive
to extra known names on supported results. **Annotated safety can fail**
even for two observationally equal programs with the same run posts.

These are new Silmaril proofs over the released SC pool. Names below
are in `SSA.Refinement.Outbox`. They use Krishnaswami's four-observation
`Pool.LeSRev` with safety on both sides. The corresponding source files
are under `lean/SSA/SC/Thread/`, especially `PoolEnv`, `PoolParts`,
`SafeD`, `PoolLoopCong3` and `PoolLawForkJoin`. No change to a port,
scheduler or domain of refinement is required.

## What a finite observer can see

The [recorder][defs] follows the original environment. At any point
it can accept **any** collection label `cont i x r o` and retain it
together with the preceding environment state and the combined resources.
It then makes no more moves. Pool steps can still occur.

| [Public theorem][transfer] | Guarantee |
|---|---|
| `named` | Fixing the observer's permanent names respects every recording move. All the label's names come from the pool. The resource joins determine the new part. |
| `seen_iff` | In a fitting pool, an outbox entry is reachable exactly when the recorder can reach the corresponding state. Recovery projects the prefix **before** collection back into the original environment. |
| `transfer` | Finite coverage from the lower to the upper program preserves the observer state, thread id, result, part and optional run token. The matching pool, path and known-name set may differ. |
| `constant` | The outbox obligation `Returns` passes from upper to lower, including exclusion of results from other threads. Only finite observations are needed. There is no equivariance requirement on the post. |
| `down`, `returns_iff` | With W1 and the safety domain of the order, both knowledge sets contain the initial names and the support of the pair of result and part. `Independent` asks for identical membership on such sets. |

For instance, requiring the result's support to be known in addition
to a fixed predicate is allowed. The recorder needs no private
name selected in advance. The theorem does not promise transfer for
a post that inspects unrelated names acquired along a run.

## Faults and stops

[Decision 67 run triples](run-validity.md) use actual stop events and
prove equivalence with these checks for fixed stop posts.

The [run conditions][runs] require support of the tree, the outbox
clause and a bound at every reachable prefix from every named, fitting
start allowed by `StopOk`.

* [`valid_of_safe`][api] (H2) assumes both posts grow with knowledge.
  `KeptRev.reach` preserves the return predicate. Good pools exclude
  `Pool.Fault` and give `Local`, the action clause of `SafeDFRev`
  on **every frame**, with outcomes fresh for the known names.
  For persistent actions `local_frame` needs freshness only for the
  action and the framed heap.
* [`principal`][api] keeps the original stop predicate while the
  principal thread is live. Fresh forks cannot reuse its known id.
  `StopBound` checks the deposit even at a live stop node, for all
  larger knowledge sets. `stop_after` applies this to any actual
  suffix. This suffices for the history clause (R-s), whether the
  deposit enters the table or the rest. It does not recover stop
  histories from outboxes or final tables.
* [`valid_constant`, `valid_down`, `valid_iff`][api] (H3) combine
  these results for a **monotone stop post**. The lower tree's own
  safety supplies the fault and stop bounds. Only the return obligation
  is transferred by coverage. The indexed version uses W1 and
  `Independent`. No assertion here drops safety from the order or
  transfers arbitrary stop histories from coverage alone.

## Standard heap example

[N5][n5] starts with the zero cell at a known address. Both fork
annotations are the standard precise formula `l ↦ −`. The child
stops immediately. The parent joins, reads the cell and returns unit.
`observations` combines the fork–join law with the discarded owned
read, giving equivalence to immediate return and `read_only`.

| Test on a fixed exit predicate P | Exact requirement |
|---|---|
| `N5.run_iff` | P admits the original zero cell. |
| `N5.safe_iff` | P admits the cell with **every** value. |

`N5.separation` (H4) takes P to be `l ↦ 0`. The value 1 witnesses
failure of the universal join obligation. `starts` and `ends` give a
fitting start and a reachable empty pool with the zero cell in its
outbox. This is existence of a completed run and a bound on returns,
with no fairness or universal termination claim.

`narrow` proves the exact post with `l ↦ 0` as both fork annotations.
`erase` gives the same unannotated tree. The earlier
[two-value language](join-invariant.md) rules out reannotation there.
Its support and read proofs are adapted here. The obstruction for
standard formulas concerns the **fixed** annotations.

## Reproduce

The [return client][client] collects the zero cell at address 7 from
thread 3. The [stop client][stop] exercises a detached stop that puts
a cell in the rest and leaves the outbox empty.

```sh
root=Silmaril.SSA.Refinement.Outbox.N5
lake build --wfail "+$root"
for test in Client Stop Audit; do
  lake env lean -DwarningAsError=true "tests/ssa/refinement-outbox/$test.lean" || exit 1
done
lake env leanchecker --fresh "$root"
make check CHECK_TARGETS="+$root"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/Refinement/Outbox/Defs.lean
[transfer]: ../../../../Silmaril/SSA/Refinement/Outbox/Transfer.lean
[runs]: ../../../../Silmaril/SSA/Refinement/Outbox/Runs.lean
[api]: ../../../../Silmaril/SSA/Refinement/Outbox/Thms.lean
[n5]: ../../../../Silmaril/SSA/Refinement/Outbox/N5.lean
[client]: ../../../../tests/ssa/refinement-outbox/Client.lean
[stop]: ../../../../tests/ssa/refinement-outbox/Stop.lean
