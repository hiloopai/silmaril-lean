# Milawa Level 11 skeleton compilation

Import `Silmaril.Logic.Milawa.Level11.History.Thms` for Boolean source
acceptance and ordered same-context witnesses. Import
`Silmaril.Logic.Milawa.Level11.Wrapper.Thms` to obtain the concrete
INDUCT, FERTILIZE, substitution and elimination environments from the
local wrapper. Both paths consume already-lowered Level 1 children.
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

### Ordered history completeness

The executable `sourceLevel.check` checks the typed source guards and
the supplied Level 1 child forest. `Skeleton.history_witness` proves that
a source-checked history with a checked current `GoalVector` has a checked
vector for the exact ordered original goals, including duplicates.
Each backward step uses its concrete compiler theorem, or the landed
Level 7 `Split.Level7Adapter.first_witness` / `all_witness` for SPLIT.
`CompilerContext` supplies concrete tactic environments and the inherited
`Level6.SourceContext`. `check_witness` extracts a checked Level 1 appeal
for the requested original claim and `check_sound` applies Level 1
semantics. These theorems require `Skeleton.bridgeOk` separately from
Boolean source acceptance. [Pinned traversal and proof obligations][history-proof] ·
[Level 7 split handoff][split-topic]

`Skeleton.compileHistory_complete` certifies the executable history result
when `Skeleton.runtimeSupported` holds. `Wrapper.Input.historyCheck`
checks this condition along with the local wrapper guard, bridge checks
and child forest. `Wrapper.compile_complete` produces the first
reconstructed appeal for the requested original claim on this executable
path. Both SPLIT tags use the existential path above.

For USE, `Skeleton.bridgeOk` checks `Bridge.useEnvOk`. For each CLEANUP it
checks `Bridge.cleanupEnvOk` or direct subsumption of every old clause by a
current clause. `Wrapper.staticOk` supplies the checked INDUCT, FERTILIZE,
conditional substitution and ELIM facts. DISTRIBUTE uses the FERTILIZE
environment. [Local and environment checks][guard]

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

The generalization and world-step guards yield checked backward vectors.
The positional split and append interfaces stage the four rewrite
tactics' residuals, untouched tails and forced arguments.
[Backward vectors and rewrite partitions](milawa-level11-rewrite-partitions.md)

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
checks. The typed wrapper checks the global definition table and fixed
arity profile and supplies the INDUCT, FERTILIZE, conditional substitution
and destructor elimination membership obligations.
The cumulative envelope and lower-level recursion have separate dependencies below.
[Wrapper facts](milawa-level11-induct.md#skeleton-dispatch-and-source-wrapper)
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
| `SIMPLE-CHANGE-WORLD`, `E/D`, `CREATE-THEORY`, `RESTRICT`, `UPDATE-NOEXEC`, `CHEAPEN` | Requires the unchanged ordered vector and the fields inspected by each guard. The type carries the required tuple shape. `RESTRICT` checks term syntax and `UPDATE-NOEXEC` checks both function-symbol lists. The proof vector passes through. Uninspected fields, world-update execution and world generation are outside this port. |
| `CONDITIONAL-EQSUBST`, `CONDITIONAL-EQSUBST-ALL` | Use the first correctness appeal followed by applicability and replacement, in source order. The first variant returns the exact input tail. The all variant pairs the two blocks by the old goal count. [First][eqsubst] · [All][eqsubst-all] · [Checked lowering](milawa-level11-conditional-eqsubst.md) |
| `DISTRIBUTE-ALL` | Checks NIL extras and the exact source transition on proper goal clauses. Reconstructs one checked appeal per old clause via the shared FERTILIZE environment. [Source][distribute] · [Standalone port #7096][distribute-topic] |
| `ELIM-FIRST`, `ELIM-ALL` | Recompute the selected variable and the two fresh names from the old clause and extras. Compile each singleton pass-through or two-child elimination block in source order. FIRST returns the exact input appeal tail. [Source][elim] · [Checked lowering](milawa-level11-elim.md) |
| `FERTILIZE` | Checks either orientation of the exact negative equality hypothesis and the ordered first-clause replacement. The wrapper facts suffice to build a checked old goal and preserve the input tail appeals. [Source][fertilize] · [Checked lowering](milawa-level11-fertilize.md) |
| `INDUCT` | Checks the exact basis, ordinal, induction and measure child vector with the old tail. Converts the prefix to the exact Level 1 premises and builds a checked induction node. [Source][induct] · [Checked lowering](milawa-level11-induct.md) |
| `SPLIT-FIRST`, `SPLIT-ALL` | Check IF lifting, split bounds and exact residual lengths. The checked Level 7 witnesses use the same-context ordered child rows, including empty rows and the FIRST tail. [First][split-first] · [All][split-all] · [Level 7 handoff][split-topic] |
| `USE` | Checks the extras appeal in Level 1 and recomputes the first clause with the exact prepended negated formula encoding. The tail must be identical. With the checked bridge entries, removes that literal by the formula compiler and two modus ponens steps. [Source][use] |
| `UREWRITE-FIRST`, `UREWRITE-ALL` | Need Level 9's `RW.WORLD-UREWRITE-LIST-BLDR`, with first-match world and theory lookup, exact fast results or recomputed slow traces, and residual proof transport through the ordered traces. [First][urewrite-first] · [All][urewrite-all] |
| `CREWRITE-FIRST`, `CREWRITE-ALL` | Need Level 10's `RW.CREWRITE-CLAUSE-PLAN-COMPILER`. Both require exact plans and progress. The first variant checks the optional first residual, untouched tail and the plan’s forced clauses, in that order. The all variant collects every residual and appends clauses from the combined, last-occurrence-deduplicated forced goals. Both builders derive the forced formulas from their child clauses. [First][crewrite-first] · [All][crewrite-all] |
| `WATERFALL` | Needs the recursive waterstep validator and proof partition. Its urewrite nodes call the Level 9 world builder. Its crewrite nodes use the Level 10 plan compiler, including the clause-to-forced-formula bridge. The standalone STOP/SPLIT slice validates the exact recomputed tree and reconstructs the ordered checked root proofs. [Standalone WATERFALL](milawa-level11-waterfall.md) · [Validator][waterfall-guard] · [Compiler][waterfall] |

### Pending local cases

This integration covers the thirteen logical and six world-only tags listed
above with checked witnesses. The remaining five exported logical tags
have the following outstanding integration points.

| Pinned methods | Remaining proof handoff |
| --- | --- |
| `TACTIC.UREWRITE-FIRST-COMPILE`, `TACTIC.UREWRITE-ALL-COMPILE` | Recompute `rw.fast-world-urewrite-list` or `rw.world-urewrite-list` and their list-list variants using the checked world and first-match theory. The slow guard needs exact stored traces. Lower through `rw.world-urewrite-list-bldr` / `rw.world-urewrite-list-list-bldr` and general Level 8 `RW.COMPILE-TRACE`; the fast builder also needs slow traces. [First][urewrite-first] · [All][urewrite-all] |
| `TACTIC.CREWRITE-FIRST-COMPILE`, `TACTIC.CREWRITE-ALL-COMPILE` | Validate the exact `rw.crewrite-clause-planp` / `rw.crewrite-clause-plan-okp` records. Fast recomputation must agree on the optional residual and the ordered deduplicated forced goals. Slow recomputation must agree on the exact CCSteps. `rw.crewrite-clause-plan-compiler` and its list builder need checked `RW.CCSTEP-LIST-BLDR` lowering, including slow proof data for fast plans. The general singleton clausification and live partition handoff are staged separately. [Rewrite prerequisites #7094][live-rewrite-topic] · [First][crewrite-first] · [All][crewrite-all] |
| `TACTIC.WATERFALL-COMPILE` | Check the exact proper seven-field extras `(wsteps theoryname strategy maxdepth windex ufastp cfastp)`, including Boolean flags, symbol theory, natural depth and the first matching world. `tactic.waterfall-okp` requires exact `rw.waterfall-list` recomputation, ordered roots equal to the fixed old clauses, and the exact changed STOP frontier from `rw.waterfall-list-subgoals`. `rw.waterstep-list-compiler` needs recursive shape, arities, world validity and node guards. [Outer guard][waterfall-guard] · [Recursive guard][waterstep-validation] · [Compiler obligations][waterfall-obligations] |

The WATERFALL compiler traverses substeps in source order. STOP selects
a checked appeal by its exact formula from the shared frontier proof
pool via `logic.find-proof`. UREWRITE consumes one rewritten child and
uses `rw.world-urewrite-list-bldr`. CREWRITE uses the validated plan,
optional residual first and its forced singleton clauses next. It
calls `clause.prove-arbitrary-formulas-from-their-clauses` and
`rw.crewrite-clause-plan-compiler`. SPLIT uses the complete ordered
child row with `clause.split-bldr`, for which Level 7 supplies the local
existential witness. The standalone witness proves recursive transport for STOP and SPLIT.
The live rewrite branches need the producer and checked child-to-parent
contracts. The five pending tags have no constructor in the local
`Tactic` grammar. [Standalone WATERFALL](milawa-level11-waterfall.md) ·
[STOP and rewrite builders][waterfall-node-builders] · [Recursive compiler][waterfall-obligations]

Both ELIM tags declare `axiom-cons-of-car-and-cdr`, `axiom-reflexivity`,
`theorem-commutativity-of-pequal`, `theorem-transitivity-of-pequal`,
`theorem-substitute-into-not-pequal`, `theorem-reflexivity-of-equal` and
`theorem-symmetry-of-equal`. The pinned declaration names
`build.disjoined-commute-equal` alongside
`tactic.conditional-eqsubst-bldr`. The executed builder calls
`build.disjoined-commute-pequal`, whose commutativity requirement is
inherited through the conditional replacement builder.
[ELIM builder obligations][elim-bldr] · [Typed obligation inventory][elim-topic]

The generalization implementation follows the source replacement traversal,
including lambda actuals and the exclusion of bound bodies.
`generalizeClause_derives` proves the instantiation reversal for a
well-formed clause and a fresh variable. Cleanup follows the source passes. The checked normalizer handles all six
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

The cumulative `LEVEL11.PROOFP` envelope needs the exact static profile,
including the transitive `@obligations` union for `TACTIC.COMPILE-SKELETON`
and `LEVEL10.STEP-OKP`. It also needs `LEVEL11.PROOFP-AUX` recursion over
the ordered children and the `LEVEL11.STEP-OKP` Level 10 fallback. This
integration consumes already-lowered Level 1 children. The separate
`Level11.Envelope` topic stages the pinned eight axiom memberships,
43 theorem memberships and ten arities. Its `Envelope.step` and
`Envelope.step_inherited_derives` use the staged Levels 8–10 predecessor
signature rooted in `Level6.PriorStep Prior` and the parameterized Level 7
appeal. The landed Level 6 checker accepts concrete `Level6.Extras` and
dispatches directly into Level 5. The staged wrappers need a signature port
before attachment to the landed base here. The local wrapper checks
`ctx.definitions`, whereas the envelope checks its separate definition
spine. A future projection needs that relation and the actual inherited
guard and soundness facts for Level 8 traces and CCSteps, Level 9
world rewriting and Level 10 plans.
[Level 11 dispatcher][level11] · [Outer wrapper][outer-wrapper] ·
[Cumulative envelope #7098][envelope-topic]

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

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.World.Tests +Silmaril.Logic.Milawa.Level11.Tests +Silmaril.Logic.Milawa.Level11.Induct.Tests +Silmaril.Logic.Milawa.Level11.Fertilize.Tests +Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Tests +Silmaril.Logic.Milawa.Level11.Elim.Tests +Silmaril.Logic.Milawa.Level11.Wrapper.Tests +Silmaril.Logic.Milawa.Level11.Elim.Tests +Silmaril.Logic.Milawa.Level11.Distribute.Tests +Silmaril.Logic.Milawa.Level11.Split.IntegrationTests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/Wrapper/Tests.lean
lake env leanchecker --fresh Silmaril.Logic.Milawa.Level11.Wrapper.Tests
```

The regression module exercises a goal-changing history that combines both
generalizations, cleanup and a world step. It also checks reordered or
invalid children, wrong claims, missing bridge entries, lambda scope,
world lookup order and arity and environment checks. It covers complete
cleanup with empty and nonempty residual vectors and `USE` on a formula
with both negation and disjunction. The wrapper tests compile a mixed
FERTILIZE and INDUCT history and preserve two tail appeals with equal
conclusions and different proof methods. The combined history exercises both conditional substitution tags, INDUCT,
FERTILIZE, USE and a world step through the same dispatcher. It rejects a
reversed child vector and unchecked children with unchanged claims. The
wrapper regressions also distinguish full CLEANUP discharge from direct
subsumption. The split integration fixture mixes a zero-length FIRST
row, bounded ALL, ELIM and DISTRIBUTE, with duplicate tail conclusions.
It checks accepted and rejected Boolean inputs and applies the same
ordered history theorem. The test modules print the axiom dependencies
of the public contracts.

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
[history-proof]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L599-L694
[elim-bldr]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/elim.lisp#L723-L767
[waterfall-obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1677-L1740
[outer-wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L273-L316
[distribute-topic]: https://github.com/hiloopai/silmaril-lean/pull/7096
[split-topic]: https://github.com/hiloopai/silmaril-lean/pull/7095
[live-rewrite-topic]: https://github.com/hiloopai/silmaril-lean/pull/7094
[envelope-topic]: https://github.com/hiloopai/silmaril-lean/pull/7098
[elim-topic]: https://github.com/hiloopai/silmaril-lean/pull/7101
[waterstep-validation]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L568-L719
[waterfall-node-builders]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/waterfall.lisp#L1403-L1627
