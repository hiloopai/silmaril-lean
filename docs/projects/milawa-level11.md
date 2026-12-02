# Milawa Level 11 skeleton compilation

Import `Silmaril.Logic.Milawa.Level11.Thms` for the typed guard, the checked
compiler and its `Level1.Derives` contract. This is an independent slice of
`TACTIC.COMPILE-SKELETON` over the shared Level 1 checker.
The source is ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Shared Level 1 checker](milawa-level1.md) · [Source tree][source] · [License](../../NOTICES/milawa/LICENSE.md)

## Source guard and checked compiler

- `Skeleton` represents the four-field skeleton record after decoding. The
  original record terminates the history. The source ignores its extras and
  history fields. Each recorded goal is a nonempty clause of syntactically
  valid terms with the context's arities. A goal vector can be empty. A
  literal is `¬(term = 'NIL)`. A clause is a right-associated disjunction
  whose singleton case is the literal itself. [Skeleton shape][skeleton] ·
  [Skeleton arities][skeleton-arity] · [Clause formula][clause]
- `sourceAccepts` checks the method, every history transition in the
  supported tactic grammar, claim membership in the original formula vector,
  and exact equality with the ordered current child conclusions.
  `sourceAccepts_iff` states these tests. Its inputs are the typed appeal's
  fields after appeal shape checking. `Input.sourceOk` adds the world-list
  checks described below. [History checks][history] · [Local appeal guard][guard]
- `compile` also checks every supplied child appeal in Level 1. It walks
  backward, verifies the ordered output conclusions at each step, checks
  the reconstructed forest in Level 1, and selects the first proof of the
  claim. `compile_checked` certifies the returned witness in the original
  context. `level_refines` and `level_contract` expose that result through the
  shared interfaces. The source tactic guard and the bridge's checked
  table prerequisites are separate. [Backward traversal][traversal] ·
  [Source root selection][selection]

### Backward goal vectors

Import `Silmaril.Logic.Milawa.Level11.Goals.Thms`. A `GoalVector ctx goals`
carries Level 1 appeals, exact ordered equality with `goalFormulas goals`,
and `Level1.Appeal.checkForest ctx proofs = true`. `GoalVector.check` builds
the vector from ordinary appeals and `GoalVector.check_complete` gives its
success conditions. `GoalVector.pop` and `GoalVector.push` use an exact
clause formula to extract or prepend a checked appeal. They preserve the
unchanged tail, including duplicates. A `BackwardStep ctx old current`
consumes this checked current vector and returns an optional checked
previous vector. An independent tactic can prove totality under its own
guard without importing the Level 11 dispatcher.

`Goals.Partitions.Thms` adds positional `GoalVector.split` and
`GoalVector.append`. The split uses the length of the goal prefix,
preserves the exact appeals on both sides, and has a checked
concatenation theorem. Identical formulas can occupy multiple roles.

### Generalization and world extras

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

### Supplied worlds

The Level 11 call site uses `worldsOk` from the shared world topic. It
checks every supplied world, even if this skeleton has no rewriting
step. `World.find` and `World.theory` preserve first-match lookup for
rewriter callers. `World.find_ok` transfers the three checks from a
validated list to a selected record.

| Source projection | What the checker establishes |
| --- | --- |
| `tactic.worldp` | All 18 source fields are represented. The index and limits are naturals, flags are booleans, and symbol names, pairs and force modes follow their typed representations. The executable shape checks traverse noexec names, definitions, theory branches and buckets, and all rules. They check rule term syntax, including restrictions and critical hypotheses, and the theory node's leading-symbol condition. |
| `tactic.world-atblp` | Checks each rule's hypothesis terms, equivalence arity, endpoints, and critical hypotheses, plus definition equations. Syntax restrictions have only the shape check. |
| `tactic.world-env-okp` | Checks each rule-clause formula in the theorem table and each definition equation in the axiom table. This traverses both the theory buckets and `allrules`. |

The scalar tuning fields have their type checks. Their effects on rewrite
search and world-update execution belong to the consuming tactics. This
slice uses the direct per-world checks corresponding to the source fast
checks. Global definition-table checks and the fixed-arity profile belong to the
outer wrapper.
[Shared world contract](milawa-world.md) · [World shape and arities][world] ·
[Rule shape and arities][rule] · [World environment][world-env] ·
[Static checks][static] · [Fast arity check][fast-world-arity] ·
[Fast environment check][fast-world]

### Exported tactic cases

The export has 18 logical tactics and six world-only tactics. NIL terminates
the skeleton. `SKIP-FIRST` and `SKIP-ALL` appear only in the ACL2 host
branches. [Exported guard and environment dispatch][dispatch] ·
[Exported builder dispatch][builders]

| Source tactic | Typed guard and witness coverage |
| --- | --- |
| `GENERALIZE-FIRST` | Requires a first clause, freshness there, real progress, and the same tail. Reverses replacement with one instantiation. |
| `GENERALIZE-ALL` | Requires a nonempty vector, freshness throughout and the exact replacement vector. The source guard permits an unchanged vector. Reverses replacement with a vector of instantiations. |
| `CLEANUP` | Recomputes negation normalization, obvious and complementary clause removal, absurd literal removal, last-occurrence literal deduplication and ordered superset removal. Requires progress and rejects an empty residual clause. With the checked source table entries, builds every old goal, including clauses closed by an obvious literal or complementary pair. Restores original term forms and exact order. Direct subsumption can also run without the bridge entries. |
| `SIMPLE-CHANGE-WORLD`, `E/D`, `CREATE-THEORY`, `RESTRICT`, `UPDATE-NOEXEC`, `CHEAPEN` | Requires the unchanged ordered vector and the fields inspected by each guard. The extras projector checks the required tuple shape. `RESTRICT` checks term syntax and `UPDATE-NOEXEC` checks both function-symbol lists. The proof vector passes through. Uninspected fields, world-update execution and world generation are outside this port. |
| `CONDITIONAL-EQSUBST`, `CONDITIONAL-EQSUBST-ALL` | Need `tactic.conditional-eqsubst-lemma1` and the single/list conditional replacement builders. [First][eqsubst] · [All][eqsubst-all] |
| `DISTRIBUTE-ALL` | Needs the type 1 and type 2 literal-selection and substitution builders in `distribute.try-distributing-clause-list-bldr`. [Source][distribute] |
| `ELIM-FIRST`, `ELIM-ALL` | Need `elim.elim-clause-bldr` and its list wrapper, including the selected destructor elimination evidence. [Source][elim] |
| `FERTILIZE` | The independent integration in #7080 provides the exact negative equality selection, checked replacement and untouched tail. [Source][fertilize] · [Integration][induct-fertilize] |
| `INDUCT` | The independent integration in #7080 supplies the ordered basis, ordinal, induction and measure clause conversions. [Source][induct] · [Integration][induct-fertilize] |
| `SPLIT-FIRST`, `SPLIT-ALL` | Need `clause.split-bldr` and `clause.split-list-bldr`, including IF lifting, the split bounds and exact partition of child proofs. [First][split-first] · [All][split-all] |
| `USE` | Checks the extras appeal in Level 1 and recomputes the first clause with the exact prepended negated formula encoding. The tail must be identical. With the checked bridge entries, removes that literal by the formula compiler and two modus ponens steps. [Source][use] |
| `UREWRITE-FIRST`, `UREWRITE-ALL` | Need Level 9's `RW.WORLD-UREWRITE-LIST-BLDR`, with first-match world and theory lookup, exact fast results or recomputed slow traces, and residual proof transport through the ordered traces. [First][urewrite-first] · [All][urewrite-all] |
| `CREWRITE-FIRST`, `CREWRITE-ALL` | Need Level 10's `RW.CREWRITE-CLAUSE-PLAN-COMPILER`. Both require exact plans and progress. The first variant checks the optional first residual, untouched tail and the plan’s forced clauses, in that order. The all variant collects every residual and appends clauses from the combined, last-occurrence-deduplicated forced goals. Both builders derive the forced formulas from their child clauses. [First][crewrite-first] · [All][crewrite-all] |
| `WATERFALL` | Needs the recursive waterstep validator and proof partition. Its urewrite nodes call the Level 9 world builder. Its crewrite nodes use the Level 10 plan compiler, including the clause-to-forced-formula bridge. The other waterstep cases are `STOP` and `SPLIT`. [Validator][waterfall-guard] · [Compiler][waterfall] |

The generalization implementation follows the source replacement traversal,
including lambda actuals and the exclusion of bound bodies.
`generalizeClause_derives` proves the instantiation reversal for a
well-formed clause and a fresh variable. The cleanup normalizer handles all six
negative term spellings and arbitrary nested parity. It builds a
propositional implication from the normalized literal to the original.
A normalized goal can be discharged by base evaluation of a non-NIL
constant, by the source NOT-of-NIL bridge, or by a complementary pair.
Every remaining goal contains a residual clause. `cleanup_cover` proves
this after stripping absurd literals, deduplicating terms and removing
supersets. The compiler transports the chosen proof and reconstructs the
original ordered vector. [Cleanup guard][cleanup] · [Cleanup passes and
builder][clean] · [Subset operation][subset] · [Propositional
derivations][prop] · [Negative spelling standardization][standardize] ·
[Quoted constant disequality][quoted-disequality]

`USE` compiles `a = b` to `(EQUAL a b)`, negation to `(IF code NIL T)`,
and disjunction to `(IF left T right)`. Its recursive builder certifies
both `¬F ∨ code = T` and `F ∨ code = NIL`. The checked extras appeal
gives the former branch. The source NOT bridge yields
`(NOT code) = NIL` and discharges the prepended literal. The rest of the
checked vector is reused. [Formula compiler][formula-compiler] ·
[USE guard and compiler][use] · [NOT bridge][not-bridge]

The `compileCleanup_complete` and `compileUse_complete` theorems start
with the source guard, the skeleton's arity checks, a checked current
vector and the relevant ambient bridge check. They prove the executable
compiler returns a checked backward vector. The ambient checks use
`Level1.step` on the exact source table entries, with theorem and axiom
membership kept distinct. They do not add entries to the caller's
context. The local source guards alone can accept when the builder's
entries are absent, as the source local check does. [Source builder
obligations][builders]

| Ambient bridge check | Exact entries required |
| --- | --- |
| `Bridge.useEnvOk` | `IF/3`, `EQUAL/2`, `NOT/1`. Axioms `axiom-equal-when-same`, `axiom-equal-when-diff`, `axiom-if-when-nil`, `axiom-if-when-not-nil`. Theorems `theorem-if-when-same`, `theorem-commutativity-of-pequal`, `theorem-transitivity-of-pequal`, `theorem-not-t-or-not-nil`, `theorem-not-when-not-nil`. |
| `Bridge.cleanupEnvOk` | `IF/3`, `EQUAL/2`, `NOT/1`, `IFF/2`. Axioms `axiom-reflexivity`, `axiom-equal-when-same`, `definition-of-not`. Theorems `theorem-commutativity-of-pequal`, `theorem-transitivity-of-pequal`, `theorem-not-t-or-not-nil`, `theorem-not-when-nil`, `theorem-not-when-not-nil` and the four `clause.theorem-standardize-*` entries for EQUAL and IFF. |

[Base axioms][axioms] · [Propositional equality builders][pequal] ·
[IF builder][if-bridge] · [NOT builder][not-bridge] ·
[Negative spelling standardization][standardize]

### Ordered rewrite handoff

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

### Wrapper assumptions and remaining scope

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

## Source file fingerprints

| File under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `levels/level11.lisp` | `25453e76f9a639a0682984d3d6efb8e30004c8cb380edf5ddc8eeb7f74fb238f` |
| `tactics/compiler.lisp` | `6adf6485ef176ce5c310d8b890797a45245a131242ec81654309257d0bf60a15` |
| `tactics/skeletonp.lisp` | `ee9a31e26f6c490c95a41d126e10bc8d9f480dc98e9d8b30339d0d10d866be15` |
| `tactics/worldp.lisp` | `35365551ce5e4e72e1550f8f161dde5e59b3c8eccec0276e70898bb09f6301bd` |
| `tactics/world-check.lisp` | `b8671a0b174de0b8ef689a74116daa6592703461293e161f1f17db71d21f83c5` |
| `tactics/simple-world-change.lisp` | `253612647877d8bc7200ead4e6d04df9778b75687fa15f3ae7d087310c510a64` |
| `tactics/theory-change.lisp` | `1984ec2514c84ca16755165facbbc197eabbd3910332f7943c01013e05575f0d` |
| `rewrite/rulep.lisp` | `521c9d758f0873266a15de6936e58efa7c54af463d73242563668548e76db987` |
| `rewrite/theoryp.lisp` | `abd72b4c3bcd15c86c98d2e46eac0600bd8a478728c241441cd55a8d4c7e4c8e` |
| `rewrite/definitions.lisp` | `c9d6557bce4af6f2526caf57a0553ff61bb0bb2ecd13437a02eb85b6f59db5f1` |
| `tactics/generalize-first.lisp` | `00591aa33e1a7e7abe484742932e7cefa2e1ee8e7d1724cf89c3cc29d4b19fca` |
| `tactics/generalize-all.lisp` | `995b159c16850cf97932b3077cefe6d93d2681b9b1fea5b4557e5d27dd59d6e7` |
| `logic/replace-subterm.lisp` | `6d0c8e03467da62f0e206379d4dc66a35c5d31fc199031b3f2d3b03cf5c8dfa3` |
| `tactics/cleanup.lisp` | `b6fbcbb0a7f1a37e5f234b87147e903c89bd1914b8bd3291708d5e35179079f7` |
| `clauses/clean-clauses.lisp` | `b271c85672bf76529316e07b457a62b26ddce99e054cd53d6cfae369d5c237b1` |
| `utilities/extended-subsets.lisp` | `163107eb8d6b0ecffe7890b196fc4bb597e62055b815b06f77a751111543ebfa` |
| `build/disjoined-subset.lisp` | `84829b3321db2de6e359d4f090600ef36800ff962b99d02bcfbf3d75cbd42b56` |
| `build/prop.lisp` | `5a703171d86298ca3d30129d4c9c13fcfcb1b30e4818738d3b7b6e147513cbd4` |
| `build/axioms.lisp` | `346d8991d832c74e103f5746102caa410580c7d999afc9b39221424ebf4cd298` |
| `build/formula-compiler.lisp` | `14b9cd0fc65003d72b26ad23009ae567457f09f638b77637ba4fd171a530131c` |
| `build/pequal.lisp` | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |
| `build/not.lisp` | `d14b17aea15aab366b76f7aa5a490a068d8cac77909e48b4626e471e324d300e` |
| `build/if.lisp` | `950bdf9cfe11a367cba9240f3245f2f2838d51e5f99c3208a88cba0b43b5779f` |
| `build/equal.lisp` | `8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1` |
| `clauses/basic-bldrs.lisp` | `9924f186deb762a3c1eff3560bc458d715660446a25594f0bbb312f38797fffd` |
| `tactics/use.lisp` | `c937156e4e81578a667fd7a00469393a6d1734a11337b7d3b905d015d8e570c9` |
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

[source]: https://github.com/acl2/acl2/tree/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/
[skeleton]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/skeletonp.lisp#L62-L73
[skeleton-arity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/skeletonp.lisp#L250-L258
[clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp#L51-L83
[history]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L563-L592
[guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L696-L714
[traversal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L599-L610
[selection]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L814-L829
[world]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L47-L99
[theory]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/theoryp.lisp#L142-L238
[rule]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L45-L195
[definition]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/definitions.lisp#L54-L64
[rule-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L273-L281
[world-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L164-L171
[lookup]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L267-L275
[static]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L273-L295
[fast-world]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/world-check.lisp#L536-L581
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L291-L361
[builders]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L403-L441
[gen-first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/generalize-first.lisp#L42-L158
[gen-all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/generalize-all.lisp#L43-L155
[replace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/replace-subterm.lisp#L41-L83
[cleanup]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/cleanup.lisp#L42-L56
[clean]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/clean-clauses.lisp#L1280-L1361
[subset]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/disjoined-subset.lisp#L1038-L1051
[prop]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L42-L195
[world-step]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L129-L169
[world-fields]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/theory-change.lisp#L179-L1045
[level8]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L42-L59
[urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L225-L249
[crewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L273-L311
[waterfall]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1446-L1553
[level11]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L41-L57
[level8-pr]: https://github.com/hiloopai/silmaril-lean/pull/7023
[staging]: https://github.com/hiloopai/silmaril-lean/pull/7014
[fast-world-arity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/world-check.lisp#L225-L245
[elim]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/elim.lisp#L939-L1144
[eqsubst]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/conditional-eqsubst.lisp#L129-L386
[eqsubst-all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/conditional-eqsubst-all.lisp#L41-L276
[distribute]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/distribute-all.lisp#L555-L619
[fertilize]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/fertilize.lisp#L91-L421
[induct]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/induct.lisp#L563-L829
[split-first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/split-first.lisp#L44-L135
[split-all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/split-all.lisp#L121-L227
[use]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/use.lisp#L43-L148
[urewrite-first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/urewrite-first.lisp#L63-L190
[urewrite-all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/urewrite-all.lisp#L48-L158
[crewrite-first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-first.lisp#L72-L198
[crewrite-all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-all.lisp#L72-L192
[waterfall-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L568-L710
[axioms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/axioms.lisp#L41-L68
[formula-compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/formula-compiler.lisp#L66-L208
[pequal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L41-L311
[if-bridge]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/if.lisp#L125-L142
[not-bridge]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/not.lisp#L41-L128
[standardize]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic-bldrs.lisp#L73-L194
[quoted-disequality]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp#L328-L339
[split-pr]: https://github.com/hiloopai/silmaril-lean/pull/7020
[rewrite-handoff]: https://github.com/hiloopai/silmaril-lean/blob/b6de08c210bd2013b70828f5545ad88ebaa6e853/docs/projects/milawa-levels-9-10.md#closed-level-10-and-the-level-11-caller
[tuplep]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp#L1705-L1720
[simple-world-step]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/simple-world-change.lisp#L127-L139
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L273-L315
[arity-table]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L1342-L1347
[atomic-bridge]: https://github.com/hiloopai/silmaril-lean/blob/a09776e114e240be39f4f7b9a3cda011dcc855c8/Silmaril/Logic/Milawa/Level10/Premises/Defs.lean
[induct-fertilize]: https://github.com/hiloopai/silmaril-lean/pull/7080
[induct-wrapper]: https://github.com/hiloopai/silmaril-lean/blob/326db6b72835c8d60ff35e6de320bd4ffe71691c/docs/projects/milawa-level11-induct.md#skeleton-dispatch-and-source-wrapper
