# Swapping two forks when the parent can stop

[**Neel Krishnaswami**][notice] proves `fork-fork` for SC trees valid
on runs in *ssa-v2*, `notes/concurrent/refinement.md` §4.15, stage 2,
row 8, at `da05da6f8d7475cbe0d10f7d96104f91d302e04c`. The parent
may stop with any indexed postcondition `Sp`. Neither child needs
to terminate.

## Apply the law

Import the [supplement][root] or the [two tree laws][laws].
`SSA.SC.Pool.EquivR.fork_fork_runs` compares these trees in both
directions. The reply positions in `r` stay fixed.

| First fork | Second fork | Parent continuation |
| --- | --- | --- |
| Child `k₁` with contract `P₁, Q₁`, id `a` | Child `k₂` with contract `P₂, Q₂`, id `b` | `r a b` |
| Child `k₂` with contract `P₂, Q₂`, id `b` | Child `k₁` with contract `P₁, Q₁`, id `a` | `r a b` |

The child trees and their contracts are independent of the fresh ids.
Supply W1 (support of a join is the union of the supports),
equivariance of the machine and formula satisfaction, and
`ValidRuns M sem (fun _ => Set.univ) Sp D … p` for **both** orders.
The theorem does not infer validity of the swapped order.

For each fitting singleton start beside a named observer, known names
must extend `D`. The run token must admit `Sp`, or in its absence
`Sp` must be empty. The [order][order]
preserves completed pools, reachable observer states, autonomous
divergence at an observer state, infinitely many marked observer moves
and possible joint deadlock. Names may be renamed during the simulation.
The completed pool and observer state in `PoolLe.ends` match exactly.
These are possible observations across schedules.

## Why two ownership splits exist

| Public declaration in `SSA.LawRuns.SC.Pool` | Role |
| --- | --- |
| [`FFRel.start`][rel], [`ff_isim`][sim] | At a fitting start, validity gives soundness of the target pool. Its parent cannot fault at the first fork. After taking that step, soundness gives the split at the second fork. Precision identifies the child parts. |
| [`FFRel.mid`][rel], [`ff_isim`][sim] | The target takes both forks when the source takes its first. The extra child waits. Renaming keeps its id fresh until the source takes its second fork. This unmatched source step decreases the simulation index from 1 to 0. |
| [`FFRel.same`][sim] | The observer states and, at completion, the pools agree up to a permutation fixing the initial names. |
| [`FFRel.dead`][dead] | Before the second source fork, the sound parent can still step. Afterwards deadlock transfers by renaming. |
| [`LeR.fork_fork_runs`, `EquivR.fork_fork_runs`][laws] | Apply `LeR.of_pools` using the indexed simulation, then swap the arguments of the continuation for the converse. |

## Worked run

The [client][client] proves `swap` for a child that owns a part
satisfying `P` and a second child with `emp`. It derives both validity
premises from the stop, fork and join rules. For any cell `l ↦ n`,
`sameEnd` constructs a fitting start with an idle observer and a
parent run token for that cell. In one order it schedules fork, child
stop, fork, child stop, both joins and parent stop. It then transfers
the completed pool to the other order. In both runs the pool's
`rest` is exactly the original part.

```lean
module
import Silmaril.SSA.KrishnaswamiForkRuns.Thms

#check SSA.SC.Pool.LeR.fork_fork_runs
#check SSA.SC.Pool.EquivR.fork_fork_runs
#check SSA.LawRuns.SC.Pool.FFRel.start
```

## Versions and checks

This adds the eleventh thread or lock law to Krishnaswami's
[earlier ten](krishnaswami-law-runs.md). At this pin his three
remaining laws on runs are `fork-join`, `fork-first` and `fork-past`.
The [scheduling supplement](krishnaswami-fork-scheduling.md) proves
all three at `e04d168e` and adds ten topics to the same import.
Silmaril's [independent proof][independent] of `fork-fork` uses
an empty stop post and stays in `SSA.Pool`.

The [three file hashes](../delta-fork-runs.tsv) compare
`lean/SSA/SC/Thread` fork files to `85c8a51549491e30ec0193ed6b5333229ba071b8`.
The pinned `lean/` tree is `74a5d47133aa3e4a52876c20ccfeea8b0c5e6cd3`.
The [name table](../fork-runs-names.tsv) includes two new laws, the
revised relation and simulation, two lemmas about that relation and two
new proofs with unchanged threadwise signatures. The unchanged helpers
and equivalences remain in the [four-clause][old] and [five-clause][oldr]
headers. Use `SSA.LawRuns.SC.Pool` for the revised relation and its
lemmas. The earlier `SSA.SC.Pool.FFRel` alias still denotes the
threadwise relation when imported.

Krishnaswami wrote the library proofs. Silmaril adapted the module
layout and names and supplied the client and comparison on 2026-12-17.
Run from the repository root.

```sh
s=Silmaril.SSA.Krishnaswami
p=${s}ForkRuns.Thms
make check CHECK_TARGETS="+$p +${s}Dec16.Thread.PoolUnbridgeNode.Thms +${s}Runs.Std.ValidNotSafe.Thms"
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/ForkRuns.lean
lake env leanchecker --fresh "$p"
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 24 KrishnaswamiForkRuns
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[root]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thms.lean
[laws]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkRuns/Thms.lean
[order]: ../../../../Silmaril/SSA/KrishnaswamiRunSafety/Thread/PoolLeR/Defs.lean
[rel]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkFork/Defs.lean
[sim]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkFork/Thms.lean
[dead]: ../../../../Silmaril/SSA/KrishnaswamiForkRuns/Thread/PoolLawForkForkR/Thms.lean
[old]: ../../../../Silmaril/SSA/KrishnaswamiDec16/Thread/PoolLawForkFork/Thms.lean
[oldr]: ../../../../Silmaril/SSA/KrishnaswamiStageOps/Thread/PoolLawForkForkR/Thms.lean
[independent]: run-cong-thread-laws.md
[client]: ../../../../tests/ssa/krishnaswami/ForkRuns.lean
