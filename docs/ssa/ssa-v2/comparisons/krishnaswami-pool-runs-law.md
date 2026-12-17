# Law satisfaction for SC pools on runs

**[Neel Krishnaswami][notice]** proves that the [pool interpretation](run-cong-interface.md)
satisfies the concurrent laws on the order, given explicit laws for
fork, read-only regions and the model. The corrected source
requires a return witness to discard a read-only tree.

Import [`Silmaril.SSA.KrishnaswamiPoolRunsLaw.Thms`][api] for both
revisions. Import `.Conc.EqPoolRunsLaw.Thms` or `.Std.SoundRunsOrder.Thms`
under the same prefix for the corrected API alone. The names below
live in `SSA.Ref`, `SSA.SC` and `SSA.SC.Std`, with designated exports.

## Assemble the law premise

Use `satOrder_ofPool hE hI hW1 hL hF hRo hIn b` for
`(EqSemRuns.pool T hE hI hW1 hL).SatOrder 𝓔 Ax b`.
The machine assumptions are equivariance, no invention of names, the
world support law W1 and local actions. The law is an instance of
`SSA.RunOrder.Ref.CLaw` with typing premises interpreted by
`CJudg.ValidOrder`. This reading uses the effect clause on runs.
The earlier [segment judgment](krishnaswami-judg-runs.md) has a
different effect clause.

| Argument | What the caller supplies | What the assembly proves |
| --- | --- | --- |
| `hF : PoolForkLawsRuns T 𝓔` | Fork-join for children that stop, fork-first and fork-past with their locality and total-typing premises | `poolThreadLawsRuns hE hW1 hF` fills the other eleven thread and lock fields, including fork-fork. |
| `hRo : PoolRoLawsOrder T 𝓔` | Discard of a totally typed read-only region, duplication and commutation of partially typed read-only regions | `poolRoLawsOrder hEnd hTrees` gives these region laws from the corrected tree laws and `RoEndsTot`. |
| `hIn : PoolInnerLawsRuns T Ax` | Model axioms, observation and observation discard | With nonblocking model actions, `poolInnerLawsRuns hE hI hW1 hnb hAx hOD` proves observation and consumes the other two fields. |

The [generic rules][rules] also work one equation at a time.
`ceqRegRuns_pool_iff` separates the validity of both sides from
`PoolEqAtRuns`, their pointwise pool equivalence at the precondition.
The [permutation rules](krishnaswami-perm-runs.md) describe how this
comparison moves when the names, trees and owned part are renamed together.
`poolEqAtRuns_of` lifts a tree law `PoolEqTRuns` with both validity
premises. `AgreeAtAll.poolEqAtRuns` uses agreement of two model
prefixes along frames before a common supported continuation.
It needs no separate validity proof of the prefixes.

On the standard heap, use the [standard rules][std]
`satOrder_std hF hRo hAx hOD b` or
`satOrder_std_ofTrees hF hTrees hEnd hAx hOD b`.
They supply the law premise for [soundness on runs](krishnaswami-sound-runs.md).
Other soundness premises remain separate.
For the original determinacy judgment, the [standard specialization](standard-pool-assembly.md)
supplies every law input.

## Why discard changed

[Krishnaswami’s read-only tree laws](krishnaswami-pool-runs-ro.md) at
`af4f7fae` supply the corrected `PoolRoLawsTrees` record in general
SC models and on the standard heap.

In the [corrected record][defs], discard requires
`∃ e, Pool.LeRet I.Mt T.sem D c (Tree.ret e) p` as well as
support and run validity of both endpoints. `RoEndsTot T 𝓔` supplies
this witness for a total read-only typing at each part with a start.
At a part with no start the proof uses support of both endpoints and
vacuous refinement in both directions. Duplication and commutation
still use `Pool.RoR`.

The [earlier record][old-defs] asked for `RoR` and nondivergence
of the first cut. Krishnaswami explains the failure in
`notes/concurrent/refinement.md` §4.15. A tree can allocate and destroy a lock
and then diverge. Its first cut need not diverge, and the whole tree
can refine bottom. Removing it can therefore change the result.

The three superseded signatures live under `SSA.V3e4adae` only.

* `Ref.PoolRoLawsTrees` has the historical discard field.
* `Ref.poolRoLawsOrder hE hI hW1 hTrees` is conditional on that record.
* `SC.Std.satOrder_std_ofTrees hF hTrees hAx hOD b` has the same limitation.

Unchanged names are exports of the shared declarations. There is no
instance of the historical record here. The corrected headers import
none of the historical code. This port does not prove the counterexample,
construct the remaining law records, or discharge `RoEndsTot`.

## Provenance and verification

Krishnaswami wrote the definitions and proofs in `lean/SSA/SC` at
`3e4adae77e3afa317270ccc6437a6a327a5cf402` and corrected discard at
`09a15d4ccecb905ab16935211bb858940ddeeda6`.
Silmaril adapted them on 2026-12-17, split the [longer proofs][proofs]
from the headers and used the historical `S.BaseDes`, `MRen.swap9BA`
and `D16` model names. Four standard declarations already released
at `91606423` keep their existing owners.

| Source file | `3e4adae` Git blob | `09a15d4c` Git blob |
| --- | --- | --- |
| `Conc/EqPoolRunsLaw.lean` | `4d0fdc6207d87fc374b9612c34a61eb1b7c376e2` | `637c7370f3aae03cb90f52556d9865a164346051` |
| `Std/SoundRunsOrder.lean` | `5dd8312af7d98ce3626eca5d2c8507bac9054d3b` | `4091ef8077ba7783caee605b1be16c83b8a719d1` |

The [client][client] composes a join equation and tests both ways
to supply the law premise. The [audit][audit] checks both source
inventories, aliases, the discard dependencies and historical isolation.
The closure audit counts the two current and two historical header topics.

```sh
m=Silmaril.SSA.KrishnaswamiPoolRunsLaw.Thms
lake build --wfail "+$m"
make check CHECK_TARGETS="+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami-pool-runs-law/Client.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami-pool-runs-law/Audit.lean
lake env lean -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 4 KrishnaswamiPoolRunsLaw
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[api]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsLaw/Thms.lean
[defs]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsLaw/Conc/EqPoolRunsLaw/Defs.lean
[rules]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsLaw/Conc/EqPoolRunsLaw/Thms.lean
[std]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsLaw/Std/SoundRunsOrder/Thms.lean
[old-defs]: ../../../../Silmaril/SSA/KrishnaswamiPoolRunsLaw/Historical/Discard/Defs.lean
[proofs]: ../../../../Silmaril/Proofs/SSA/KrishnaswamiPoolRunsLaw/Conc/EqPoolRunsLaw.lean
[client]: ../../../../tests/ssa/krishnaswami-pool-runs-law/Client.lean
[audit]: ../../../../tests/ssa/krishnaswami-pool-runs-law/Audit.lean
