# Milawa Level 11 backward vectors and rewrite partitions

This guide covers the local generalization and world-step witnesses, the
rewrite argument partitions and their boundary with the Level 11 wrapper.
The reference is ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Skeleton compiler](milawa-level11.md) · [License](../../NOTICES/milawa/LICENSE.md)

`Goals.Partitions.Thms` adds positional `GoalVector.split` and
`GoalVector.append`. The split uses the length of the goal prefix,
preserves the exact appeals on both sides, and has a checked
concatenation theorem. Identical formulas can occupy multiple roles.

## Generalization and world extras

`Level11.Extras.Defs` projects the source extras from the standalone
object domain. Its caller supplies the individual term decoder.
Generalization extras are a dotted pair `(expr . var)`, with a syntactic
term and a variable symbol. The environment checks the expression's
arity separately. The following world extras are checked before the
typed guard checks exact equality of the old and current goal vectors.

| Method | Source extras |
| --- | --- |
| `SIMPLE-CHANGE-WORLD` | Any object. |
| `E/D` | Proper triple with a theory symbol in slot one. Slots two and three are inspected by the world updater. |
| `CREATE-THEORY` | Proper pair of symbols, the new name followed by the name to copy. |
| `RESTRICT` | Proper triple with theory and rule symbols and a term-list cons spine. The guard checks term syntax. |
| `UPDATE-NOEXEC` | Proper pair of function-symbol cons spines, add followed by remove. |
| `CHEAPEN` | Proper pair with a theory symbol in slot one. Slot two is inspected by the world updater. |

The source term-list and function-symbol-list recognizers stop at the
first final atom. The outer tuples require a final NIL. Generalization
requires a variable atom in the cdr, so a two-element proper list does
not fit that source shape. [Tuple recognizer][tuplep] ·
[World-step dispatch][world-step] · [World-step fields][world-fields] ·
[Simple world step][simple-world-step]

`generalizeFirst_guard_iff` exposes freshness in the first clause,
progress there and the exact unchanged tail. `generalizeAll_guard_iff`
exposes whole-vector freshness and exact replacement, including
unchanged results. The corresponding `*_complete` theorems start with
the skeleton's old-goal arities and a checked current vector. They
certify the actual runtime instantiations in Level 1 without extra
context entries. The first method preserves the tail appeals verbatim.
`worldStep_guard_iff` and `worldStep_complete` certify all six typed
world methods and their verbatim vectors, including an empty vector.
[Generalize first][gen-first] · [Generalize all][gen-all] ·
[World-step dispatch][world-step]

## Ordered rewrite handoff

Import `Silmaril.Logic.Milawa.Level11.Rewrite.Thms` for the projected
goal guards, checked partitions and lower-plan premise delivery.
`PlanView` carries the relevant goal fields. It distinguishes a failed
plan, which consumes its original clause and has no forces, from a
progressing plan, whose residual can be absent.

| Tactic | Current goals and backward proof roles |
| --- | --- |
| `UREWRITE-FIRST` | One changed result followed by the exact old tail. The checked split supplies the head residual and `rebuildFirst_tail` certifies that a rebuilt head leaves each tail appeal verbatim. |
| `UREWRITE-ALL` | One result per original in original order, with progress somewhere. `partitionUrewriteAll_ordered` certifies that its per-clause vectors concatenate to the input appeals. |
| `CREWRITE-FIRST` | Optional first residual, untouched tail, then the clause vector for that plan’s forced formulas. A closed plan consumes no residual. `prepareCrewriteFirst_untouched` certifies that the tail comes from precisely the middle segment. |
| `CREWRITE-ALL` | One residual per unproved plan in plan order, including failed plans, then the clauses for the last-occurrence deduplication of the concatenated forced formulas. Each row consumes a residual only if present and selects its forces in its own declared order from the checked global pool. |

`crewriteFirstProjection_iff` and `crewriteAllProjection_iff` expose the
exact layouts and progress tests. `planInput_bind_complete` uses the
Level 10 bind contract to certify the optional residual, exact forced
segment, ordered children and Level 1 checks. Once the forced clauses
are lowered, `prepareCrewriteAll_complete` proves routing succeeds
for every plan. The general bridge interface takes a whole formula
vector because a source formula can clausify to several clauses.

`ForcedBridge.atomic` uses #7040’s actual `atomicForcedClause` and
`lowerAtomicForcedList`. For a forced `a = b`, the input is the singleton
clause `[(EQUAL a b)]` and the checked output is `a = b`. This branch uses
`EQUAL/2` and the exact `axiom-equal-when-diff` entry in the axiom table.
The checked proof vector also certifies the input clause terms’ arities.
The draft stages the six files of the bridge's existing import closure
unchanged from #7040 at `a09776e114e240be39f4f7b9a3cda011dcc855c8`.
[Levels 9–10 handoff][rewrite-handoff] · [Pinned bridge][atomic-bridge]

The goal projection checks have a separate proof-production entry point.
For full source acceptance, `CREWRITE-ALL` additionally requires a
proper two-field extras tuple, and `CREWRITE-FIRST` reads its first two
fields without a tuple check. Both require a found world and validated
plans. The `UREWRITE` guards require a proper four-field extras tuple,
a found world, a Boolean fast flag, exact recomputation, and exact
stored traces in slow mode. The extra length test at the all-urewrite
partition boundary records the one-result-per-clause invariant of that
recomputation. Current rewrite adapters consume these projections
without adding tactics to the skeleton dispatcher.
[CREWRITE first][crewrite-first] · [CREWRITE all][crewrite-all] ·
[UREWRITE first][urewrite-first] · [UREWRITE all][urewrite-all]

## Wrapper assumptions and remaining scope

The source `LEVEL11.PROOFP` checks its method, empty outer child list,
proper `(defs worlds core)` triple, core appeal shape, exact claim
equality, and recursive `level11.proofp-aux`. The declared argument
guards require formula lists and an arity table of function symbols and
naturals. The executable static check requires an arity map, the ten
first-lookup arities `IF/3`, `EQUAL/2`, `IFF/2`, `NOT/1`, `ORDP/1`,
`ORD</2`, `CAR/1`, `CDR/1`, `CONSP/1`, `CONS/2`, a syntactically
valid and arity-checked global definition table contained in the axiom
table, and the shape, arity and environment checks on every world.
`@obligations level11.step-okp` checks exact axiom and theorem table
memberships from both the skeleton builder and the cumulative Level 10
fallback. These assumptions belong to the outer wrapper. The local
generalizations and world methods need just their specified guards and
checked vectors. [Wrapper and static checks][wrapper] ·
[Arity-table shape][arity-table] · [Step dispatch and obligations][level11]

#7080 owns the INDUCT/FERTILIZE wrapper projection. Its fixed arities,
global definition and world checks match those source projections. Its
table checks cover the INDUCT and FERTILIZE obligations, with their actual
formulas. The complete cumulative registry remains open. The goal-vector
entry points `check`, `pop` and `push` remain the handoff for those
methods. The split and conditional equality substitution ports are on
separate topics. [INDUCT/FERTILIZE integration][induct-fertilize] ·
[Wrapper projection][induct-wrapper] · [Split staging #7020][split-pr]

Level 9 still needs a general world rewriter and Level 8 trace lowering
through `RW.COMPILE-TRACE`. General Level 10 plans need recomputed
CCSteps and the `RW.CCSTEP-LIST-BLDR` residual and forced-vector
contract. #7023 covers restricted trace and CCStep cases. Non-atomic
clausification, world-specific tactic guards and checked lowering for
the remaining rewrites, recursive WATERFALL partitioning, elimination,
distribution and the cumulative Level 11 dispatcher remain open.
The staged skeleton consumes already checked Level 1 children. The
extras projector above handles the listed local shapes with a supplied
term decoder. Full raw appeal decoding is a separate dependency.
[Level 8 dispatcher][level8] · [Restricted Level 8 port][level8-pr] ·
[Level 9 rule][urewrite] · [Level 10 plan][crewrite] ·
[Waterfall builder][waterfall] · [Structural staging guide][staging]

## Additional source file fingerprints

| File under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `utilities/utilities.lisp` | `725b7c853fa333b3e9696a09d6cf003e96c1d8aef1abe352077379ac47f1e3cb` |
| `logic/terms.lisp` | `145434e59eb3abec1b3de18bbed8e73ae1e220eb4b26ed83791221f1d9c2705b` |
| `tactics/crewrite-first.lisp` | `264e5a97ab1ba9c2dad3c6cafff7ef52f3ca4dcda4e8fa12d268ac9c20a27fbd` |
| `tactics/crewrite-all.lisp` | `e67786081824a8318436501fff98c86cbb01be670a070c6c6accf8e5631b05a6` |
| `tactics/urewrite-first.lisp` | `9d2f67c2869d204e1dda4023e9b464e7186313f93a37018a07e41dae4c54b5aa` |
| `tactics/urewrite-all.lisp` | `945f4ba136489ee04805c1e634e7a7dcb07f3cb09e37f07878097b5de78e59f9` |
| `tactics/crewrite-world.lisp` | `ab18b45517f36d1b541803d65dc4e0fa3bfb4aad224893b52f1623ae31f90303` |
| `tactics/rewrite-world.lisp` | `96a5bd4125488af598b257ebe6dcac1e00dcfe31b2923ab8c99ff230332bc473` |

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.World.Tests +Silmaril.Logic.Milawa.Level11.Tests +Silmaril.Logic.Milawa.Level11.Rewrite.Tests'
lake env leanchecker --fresh Silmaril.Logic.Milawa.Level11.Tests
lake env leanchecker --fresh Silmaril.Logic.Milawa.Level11.Rewrite.Tests
```

The regression module exercises a goal-changing history that combines both
generalizations, cleanup and a world step. It also checks reordered or
invalid children, wrong claims, missing bridge entries, lambda scope,
world lookup order and arity and environment checks. It covers complete
cleanup with empty and nonempty residual vectors and `USE` on a formula
with both negation and disjunction. The rewrite fixtures cover closed, open
and failed plans, same-claim appeals in separate slots, exact tails and
global last-occurrence force order. Both modules audit public contracts.

[gen-first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/generalize-first.lisp#L42-L158
[gen-all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/generalize-all.lisp#L43-L155
[world-step]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L129-L169
[world-fields]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/theory-change.lisp#L179-L1045
[level8]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L42-L59
[urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L225-L249
[crewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L273-L311
[waterfall]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1446-L1553
[level11]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L41-L57
[level8-pr]: https://github.com/hiloopai/silmaril-lean/pull/7023
[staging]: https://github.com/hiloopai/silmaril-lean/pull/7014
[urewrite-first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/urewrite-first.lisp#L63-L190
[urewrite-all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/urewrite-all.lisp#L48-L158
[crewrite-first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-first.lisp#L72-L198
[crewrite-all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-all.lisp#L72-L192
[split-pr]: https://github.com/hiloopai/silmaril-lean/pull/7020
[rewrite-handoff]: https://github.com/hiloopai/silmaril-lean/blob/b6de08c210bd2013b70828f5545ad88ebaa6e853/docs/projects/milawa-levels-9-10.md#closed-level-10-and-the-level-11-caller
[tuplep]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp#L1705-L1720
[simple-world-step]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/simple-world-change.lisp#L127-L139
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L273-L315
[arity-table]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L1342-L1347
[atomic-bridge]: https://github.com/hiloopai/silmaril-lean/blob/a09776e114e240be39f4f7b9a3cda011dcc855c8/Silmaril/Logic/Milawa/Level10/Premises/Defs.lean
[induct-fertilize]: https://github.com/hiloopai/silmaril-lean/pull/7080
[induct-wrapper]: https://github.com/hiloopai/silmaril-lean/blob/326db6b72835c8d60ff35e6de320bd4ffe71691c/docs/projects/milawa-level11-induct.md#skeleton-dispatch-and-source-wrapper
