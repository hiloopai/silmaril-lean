# Milawa Level 11 backward vectors and rewrite partitions

This guide covers the local generalization and world-step witnesses, the
rewrite argument partitions and their boundary with the Level 11 wrapper.
The reference is ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Skeleton compiler](milawa-level11.md) · [License](../../../NOTICES/milawa/LICENSE.md)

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

Import `Silmaril.Logic.Milawa.Level11.Rewrite.Live.Thms` for live-world
selection, the projected goal guards and the checked proof handoff.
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
for every plan. `prepareGeneralCrewriteFirst_complete` discharges the
forced segment using the general bridge and preserves the exact middle
segment. `prepareGeneralCrewriteAll_complete` provides both the original
ordered global forced pool the source passes to each plan compiler and
the per-plan inputs used by the typed Level 10 premise binder.

`ForcedBridge.atomic` uses #7040’s actual `atomicForcedClause` and
`lowerAtomicForcedList`. For a forced `a = b`, the input is the singleton
clause `[(EQUAL a b)]` and the checked output is `a = b`. This branch uses
`EQUAL/2` and the exact `axiom-equal-when-diff` entry in the axiom table.
The checked proof vector also certifies the input clause terms’ arities.
The draft stages the six files of the bridge's existing import closure
unchanged from #7040 at `a09776e114e240be39f4f7b9a3cda011dcc855c8`.
[Levels 9–10 handoff][rewrite-handoff] · [Pinned bridge][atomic-bridge]

### General forced formulas

`clause.make-clause-from-arbitrary-formula` is exactly
`(list (logic.compile-formula x))`. The list function maps this singleton
construction in input order, including duplicates. The typed
`forcedClause` and `forcedClauses` follow those two definitions.
For a formula `F`, `proveForced` commutes the compiler's second
conclusion `F ∨ code(F) = NIL`, then applies Level 1 modus ponens 2 to
the child's exact conclusion `¬(code(F) = NIL)`. `proveForcedList`
consumes the checked child vector by position and certifies the claims
and Level 1 checks in the same context. The checked code supplies the
arity evidence for its source formula via `compileFormula_arity`.
[Pinned singleton and builder][forced-single] · [Pinned list builder][forced-list]

`lowerForcedList_complete` requires a checked vector for precisely those
clauses and the formula compiler environment for a nonempty vector.
`Bridge.formulaEnvOk` checks first-lookup `IF/3` and `EQUAL/2`, the
axioms `equal-when-same`, `equal-when-diff`, `if-when-nil`,
`if-when-not-nil`, and the theorems `if-when-same`, `pequal-commutes`,
`pequal-transitive`, `not-true-or-not-nil`. These are the eight
`Bridge.formulaSources` with their pinned statements, table kinds and
claim arities. An empty vector bypasses this environment check.
[Source formula compiler][formula-compiler]

### Live-world requests and lower checks

`LiveWorld.select` calls `World.resolve` on the table in the current
Level 1 context. `LiveWorld.tableOk`, `found` and `checked` expose the
validation of the entire table, the first matching index and the three
selected-world predicates. `LiveWorld.theory` performs the first lookup
on symbol names and yields the empty theory for an absent key or an
object outside the typed symbol-key domain. `LiveWorld.theory_checked`
carries the selected theory's shape, rule arities and environment
memberships. The lower caller also receives the selected `World`. The source control reads its noexec list, forcing
flag, beta mode, definitions, depth and four assumption flags, along with
the selected theory. Unconditional rewriting uses `urwn` and IFF mode.
Conditional rewriting uses `blimit`, `rlimit` and `rwn`.
[World lookup][find-world] · [Source control and urewrite budgets][control] ·
[Source conditional budgets][plan-validation]

| Tactic | Request projection and required lower work |
| --- | --- |
| `UREWRITE-FIRST` | `UrewriteRequest.resolve` reads the proper four-field tuple and Boolean fast flag. For the old head, fast requires the exact result of `rw.fast-world-urewrite-list` and ignores slot four. Slow requires exact stored equality with `rw.world-urewrite-list` and uses its trace RHSes. Then `urewriteFirstProjection_iff` checks progress and the unchanged tail, and `partitionUrewriteFirst` delivers the head residual and tail appeals. |
| `UREWRITE-ALL` | Uses the same extras projection. The fast and slow calls are `rw.fast-world-urewrite-list-list` and `rw.world-urewrite-list-list`. The ordered RHS vector must change somewhere. The length fact in `urewriteAllProjection_iff` follows from the source's per-clause traversal and indexes `partitionUrewriteAll`. |
| `CREWRITE-FIRST` | `resolveCrewriteFirst` reads the first two extras slots with any remainder. Its plan record must pass `rw.crewrite-clause-planp` and `rw.crewrite-clause-plan-okp` before the progress, old-head and goal checks in `crewriteFirstGeneralProjection_iff` apply. `prepareGeneralCrewriteFirst` supplies the optional residual, ordered forces and untouched tail. |
| `CREWRITE-ALL` | `resolveCrewriteAll` requires a proper pair and projects the inner plan cons spine in order, matching the source list recognizer's final-atom behavior. The same world is used for every plan. Each progressing record selects its own theory, and a failed record has no theory call. After the lower list checks, `crewriteAllGeneralProjection_iff` checks progress, original-clause order and exact goals. `prepareGeneralCrewriteAll` delivers the residual rows and the last-occurrence global forced pool. |

For conditional plans, the request checks tuple length and tag, the NIL
fast CCStep slot and the slow slot's initial cons. The lower plan shape
guard still checks clauses, a proper forced-formula list and the slow
CCStep shape and consistency with the stored prime and forces. A failed
plan passes its residual through. The fast world check compares the stored
prime (NIL when proved) and last-occurrence forced goals with
`rw.fast-crewrite-clause`. The slow world check requires the exact
`rw.crewrite-clause` CCStep list. The fast proof path also needs the slow
CCSteps. In both urewrite variants the fast proof path needs the slow
traces. The builders consume checked premises after these independent
source checks.
[CREWRITE first][crewrite-first] · [CREWRITE all][crewrite-all] ·
[Plan shape and validation][plan-validation] · [Plan list handling][plan-list] ·
[UREWRITE first][urewrite-first] · [UREWRITE all][urewrite-all]

## Live conditional plan attachment

Import `Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Thms` for
the typed CREWRITE-FIRST and CREWRITE-ALL attachment to
`Level10.Live` at `439e97058a020a6bab584dbe3ac130631893b82d`.
`Plan.sourceOk` checks a failed row's original clause shape and uses
`Level10.Live.claimsGuard` for every progressing row. The guard checks
the exact recomputed prime and forced vector in the selected world,
and the entire stored slow record when present. The premise vector
comes from `Level10.orderedPremises`. The first and all guards then
check progress and the exact Level 11 goal projections independently
of proof generation. [Live producer #7111][live-producer] ·
[Live record and recurrence scope](milawa-live-rewrite.md)

`first_witness` and `all_witness` take the independent guard,
`Level8.TraceArities`, `Level10.Live.BuildFacts` for each actual
computed batch, and the checked current vector. The formula compiler
environment is needed when the respective forced vector is nonempty.
These theorems prove existence of checked old vectors in the same
context. The builders pass the actual ordered residual and restored
forced appeals to the lower checked-record theorem. Every failed row
returns its input residual, and FIRST returns its original middle
appeals verbatim. Nonempty ALL force vectors reuse the general
singleton clausifier after global last-occurrence deduplication.
[Pinned conditional plan builder][plan-validation] ·
[CREWRITE first][crewrite-first] · [CREWRITE all][crewrite-all]

`decodeFirst` and `decodeAll` check the outer tuple projections and
the selected world before decoding records. The plan conversion checks
FAIL, FAST and SLOW tuples and the slow nonempty slot. Its codec
parameters decode individual terms, formulas and CCStep records.
This boundary handles proper inner term and force lists and a
symbol-named theory. Full raw appeal and CCStep decoding, non-symbol
theory names and dotted inner term spines remain outside the
attachment.

The mixed fixture uses a slow nonclosed plan, a failed plan and a fast
closed plan. A force from a nonempty hypbox is a disjunction. Repeated
forces test last-occurrence ordering and per-plan restoration.
Identical conclusions in the untouched tail and force segment carry
different appeal methods. The fixture also rejects the wrong world,
a reordered slow record and a reordered force vector.

## Mixed conditional rewrite

`mixedFirstOk` and `mixedAllOk` run the plan guard with
`Level9.Mixed.worldContext`. The first matching world supplies the
ordered definition spine and theory lookup. Arity and proof tables come
from the original caller. The mixed envelope checks those tables and
projects `Level10.Wrapper.SourceContext` and the formula compiler
requirements for the history witness.

`mixedFirst_witness` preserves the actual untouched appeals between
the optional prime and the forced clause suffix. `mixedAll_witness`
restores every per-plan force occurrence from the last-occurrence
global pool and appends the old clauses in plan order. The source
plan predicate accepts a well-shaped FAIL row, which passes its
original residual appeal through. FIRST requires a progressing plan
and ALL requires at least one. For each live row the derived formulas
have the exact `Level10.orderedPremises` order. The lower
`Level10.Mixed.crewrite_witness` recovers the recipe facts of the
computed record and checks the rebuilt appeal in the original
context. `Mixed.check_witness` takes concrete acceptance alone.
[Level 10 wrapper and record facts](milawa-levels-9-10-wrappers.md) ·
[Pinned plan validation][plan-validation] ·
[FIRST][crewrite-first] · [ALL][crewrite-all]

The mixed fixtures exercise both tags, first-match world and definition
lookup, shared forced occurrences, and a history containing both CREWRITE
and WATERFALL. They reject a mismatched recorded force, a reordered slow
record, missing proofs, swapped force clauses or appeals, extra force
occurrences, and exercise the general IF trace from the consolidated
lower producer.

## Mixed unconditional rewrite

The typed UREWRITE guards use `Level9.Mixed.worldContext` and the
Level 9 producer pinned at [#7116][mixed-lower]. The first matching
world supplies its definition spine, rewrite budget and first theory
binding. A missing symbol-named theory supplies the empty theory, as in
the pinned `-OKP` checks. The interactive `-TAC` functions separately
check that the named theory has a binding.

`firstOk` recomputes the old head's forward traces, requires a changed
head, and compares the exact remaining goals. `allOk` recomputes each
old row in order and requires the whole vector to change. A computed
FAIL trace can leave an ALL row unchanged and that row still consumes
its own residual. An unsupported recurrence rejects the whole step.
Slow mode compares the full typed trace vector or matrix. Fast mode
uses the supported forward RHS computation and keeps the slow traces
for proof construction. The pinned fast checker ignores its fourth
extras slot. Full raw decoding, nonsymbol theory keys and general
correspondence with the separate fast ACL2 evaluator remain outside
this typed slice. [FIRST and compiler][urewrite-first] ·
[ALL and compiler][urewrite-all] · [Level 9 producer](milawa-live-rewrite.md)

`first_witness` proves that the output tail is exactly the input tail
of appeals. `all_witness` partitions one checked forward residual per
old row and appends their rebuilt appeals in source order. Every row
passes its complete forward clause to `Level9.Mixed.urewrite_witness`,
including unchanged or obviously true literals. The cumulative
envelope supplies the Level 9 tables and the witness stays in the
original caller context. [Pinned world builder][urewrite] ·
[Positional IFF transport][forward-transport]

`forward` exposes the shared checked result before the progress test.
WATERFALL uses it for both changed and unchanged attempts, then uses
`row_witness` to pass the actual rebuilt child to the forward builder.
[WATERFALL recurrence and routing](milawa-level11-waterfall.md)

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

The concrete dispatcher gates live UREWRITE and CREWRITE paths beyond
the pinned lower producer, including reached syntax evaluator hard
errors. Conditional slow comparison uses the typed StepRecord
projection. Fast summaries come from the supported slow data, with general
fast evaluator correspondence still pending. The selected world's definition
spine is used for supported ground evaluation. WATERFALL's conditional
strategies use a checked constructor with an explicit FAIL decision.
Reached ordinary GROUND hard errors abort the computation before that
decision. [GROUND outcomes](milawa-level11-waterfall.md#ground-outcomes)
[Constructor and recursive routing](milawa-level11-waterfall.md#conditional-plan-constructor)
[Live producer #7111][live-producer] ·
[Remaining source recurrences](milawa-live-rewrite.md#remaining-source-recurrences) ·
[Level 9 world rewriter][urewrite] · [Waterfall builder][waterfall]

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
| `clauses/compiler.lisp` | `75b332c85a1038678ad80bd097aadd348538662d86d9b54f2e4f92385d02d171` |
| `utilities/deflist.lisp` | `cc52071d93a308ab00ab41491d6b339ac6839c5277b1566651ee442b01a0af63` |

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.World.Tests +Silmaril.Logic.Milawa.Level11.Tests +Silmaril.Logic.Milawa.Level11.Rewrite.Tests +Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Tests +Silmaril.Logic.Milawa.Level10.Live.Tests'
lake env leanchecker --fresh Silmaril.Logic.Milawa.Level11.Tests
lake env leanchecker --fresh Silmaril.Logic.Milawa.Level11.Rewrite.Tests
lake env leanchecker --fresh Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Tests
```

The regression module exercises a goal-changing history that combines both
generalizations, cleanup and a world step. It also checks reordered or
invalid children, wrong claims, missing bridge entries, lambda scope,
world lookup order and arity and environment checks. It covers complete
cleanup with empty and nonempty residual vectors and `USE` on a formula
with both negation and disjunction. The rewrite fixtures cover closed, open
and failed plans, same-claim appeals in separate slots, exact tails and
global last-occurrence force order. They also exercise nested formulas,
world and theory lookup order, missing theory fallback, invalid live
tables, and the distinct extras rules. Both modules audit public contracts.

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
[forced-single]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/compiler.lisp#L43-L85
[forced-list]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/compiler.lisp#L282-L321
[formula-compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/formula-compiler.lisp
[find-world]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L267-L306
[control]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L71-L151
[plan-validation]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L154-L232
[plan-list]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L566-L573
[mixed-lower]: https://github.com/hiloopai/silmaril-lean/tree/9696d6d52d57708a9017a2345295a6f9a7259ef4
[forward-transport]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/update-clause-iff-bldr.lisp#L98-L165
[live-producer]: https://github.com/hiloopai/silmaril-lean/pull/7111
