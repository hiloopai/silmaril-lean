# Milawa Level 11 skeleton compilation

Import `Silmaril.Logic.Milawa.Level11.Thms` for the typed guard, the checked
compiler and its `Level1.Derives` contract. This is an independent slice of
`TACTIC.COMPILE-SKELETON` over the shared Level 1 checker.
The source is ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Shared Level 1 checker](milawa-level1.md) · [Source tree][source] · [License](../../NOTICES/Milawa)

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
  shared interfaces. Cleanup can pass the source guard and still need a
  builder outside this slice. [Backward traversal][traversal] ·
  [Source root selection][selection]

### Supplied worlds

`World` retains the 18 source fields. Its shape check verifies definition
equations, allowed noexec names, rule syntax and each theory node's
leading-symbol condition on every bucket. Typed fields represent symbols,
natural numbers, booleans, hypothesis force modes, map entries and theory
branches. Map keys and world indices may repeat. Rule arity checks cover
hypotheses, the binary equivalence symbol, both sides, and critical
hypotheses. Rule syntax restrictions are checked for term syntax and
excluded from the source arity test. Definition arities are checked on their
equations. [World shape and arities][world] · [Theory shape][theory] ·
[Rule shape and arities][rule] · [Definition shape][definition]

Every theory rule and every rule in `allrules` needs the exact
`rw.rule-clause` formula in the theorem table. Each world definition
equation needs exact axiom membership. `worldsOk` validates every supplied
world, including unused worlds. `findWorld` takes the first matching index,
and `findWorld_ok` certifies its checks under `worldsOk`. The source places
these world-list checks in `level11.static-checksp` outside the local
`tactic.compile-skeleton-okp` guard. The port uses the direct per-world
predicates, corresponding to the source correctness results for the fast
checks. Global definition-table checks, fixed primitive arities, and
builder obligations in the cumulative dispatcher are outside this slice.
[Rule environment][rule-env] · [World environment][world-env] ·
[World lookup][lookup] · [Static checks][static] · [Fast arity check][fast-world-arity] · [Fast environment check][fast-world]

### Exported tactic cases

The export has 18 logical tactics and six world-only tactics. NIL terminates
the skeleton. `SKIP-FIRST` and `SKIP-ALL` appear only in the ACL2 host
branches. [Exported guard and environment dispatch][dispatch] ·
[Exported builder dispatch][builders]

| Source tactic | Typed guard and witness coverage |
| --- | --- |
| `GENERALIZE-FIRST` | Requires a first clause, freshness there, real progress, and the same tail. Reverses replacement with one instantiation. |
| `GENERALIZE-ALL` | Requires a nonempty vector, freshness throughout and the exact replacement vector. The source guard permits an unchanged vector. Reverses replacement with a vector of instantiations. |
| `CLEANUP` | Recomputes negation normalization, obvious and complementary clause removal, absurd literal removal, last-occurrence literal deduplication and ordered superset removal. Requires progress and rejects an empty residual clause. Rebuilds each old goal when some checked residual clause has a subset of its original literals, with arbitrary order and duplicates in the target. The other discharge and normalization builders remain open. |
| `SIMPLE-CHANGE-WORLD`, `E/D`, `CREATE-THEORY`, `RESTRICT`, `UPDATE-NOEXEC`, `CHEAPEN` | Requires the unchanged ordered vector and the fields inspected by each guard. The type carries the required tuple shape. `RESTRICT` checks term syntax and `UPDATE-NOEXEC` checks both function-symbol lists. The proof vector passes through. Uninspected fields, world-update execution and world generation are outside this port. |
| `CONDITIONAL-EQSUBST`, `CONDITIONAL-EQSUBST-ALL` | Need `tactic.conditional-eqsubst-lemma1` and the single/list conditional replacement builders. [First][eqsubst] · [All][eqsubst-all] |
| `DISTRIBUTE-ALL` | Needs the type 1 and type 2 literal-selection and substitution builders in `distribute.try-distributing-clause-list-bldr`. [Source][distribute] |
| `ELIM-FIRST`, `ELIM-ALL` | Need `elim.elim-clause-bldr` and its list wrapper, including the selected destructor elimination evidence. [Source][elim] |
| `FERTILIZE` | Needs the equality-hypothesis selection and replacement builder `tactic.fertilize-bldr`. [Source][fertilize] |
| `INDUCT` | Needs the ordered basis, ordinal, induction and measure clause builders and their conversion into the formula premises of `Level1.inductionStep` and the other Level 1 induction projections. [Source][induct] |
| `SPLIT-FIRST`, `SPLIT-ALL` | Need `clause.split-bldr` and `clause.split-list-bldr`, including IF lifting, the split bounds and exact partition of child proofs. [First][split-first] · [All][split-all] |
| `USE` | Needs `build.compile-formula` and `build.negative-lit-from-not-pequal-nil` to turn the checked appeal in extras into a proof that removes the introduced literal. [Source][use] |
| `UREWRITE-FIRST`, `UREWRITE-ALL` | Need Level 9's `RW.WORLD-UREWRITE-LIST-BLDR`, with first-match world and theory lookup, exact fast results or recomputed slow traces, and residual proof transport through the ordered traces. [First][urewrite-first] · [All][urewrite-all] |
| `CREWRITE-FIRST`, `CREWRITE-ALL` | Need Level 10's `RW.CREWRITE-CLAUSE-PLAN-COMPILER`. Both require exact plans and progress. The first variant checks the optional first residual, untouched tail and the plan’s forced clauses, in that order. The all variant collects every residual and appends clauses from the combined, last-occurrence-deduplicated forced goals. Both builders derive the forced formulas from their child clauses. [First][crewrite-first] · [All][crewrite-all] |
| `WATERFALL` | Needs the recursive waterstep validator and proof partition. Its urewrite nodes call the Level 9 world builder. Its crewrite nodes use the Level 10 plan compiler, including the clause-to-forced-formula bridge. The other waterstep cases are `STOP` and `SPLIT`. [Validator][waterfall-guard] · [Compiler][waterfall] |

The generalization implementation follows the source replacement traversal,
including lambda actuals and the exclusion of bound bodies.
`generalizeClause_derives` proves the instantiation reversal for a
well-formed clause and a fresh variable. Cleanup's proof implements the
propositional subset operation used by `build.all-superset-of-some`. It
builds literal-membership implications, combines them using
`build.merge-implications`, and applies the result by cut and contraction.
A deleted obvious or complementary clause can require a proof without
any residual premise. A term changed by negation normalization can require
a proof of the source IFF conversion. Those builders are open.
[Generalize first][gen-first] · [Generalize all][gen-all] ·
[Replacement][replace] · [Cleanup guard][cleanup] · [Cleanup passes and builder][clean] ·
[Subset operation][subset] · [Propositional derivations][prop] ·
[World-step guards][world-step] · [World-step fields][world-fields]

Level 9 lowers its world rewriter through the trace compiler, including
Level 8's `RW.COMPILE-TRACE`. Progressing Level 10 plans construct or
validate their ccsteps in the selected world and lower through the Level 8
`RW.CCSTEP-LIST-BLDR` contract, with an optional residual followed by the
exact deduplicated forced-goal vector. The restricted Level 8 port covers
typed `FAIL`, `BETA-REDUCTION` and `FORCE` leaves and the corresponding
CCStep cases. General trace and CCStep validation, world recomputation and
the forced-goal clausification bridge remain open. The cumulative
`level11.step-okp` also delegates other
methods to Level 10 and recursively checks arbitrary lower appeals.
This slice consumes already lowered Level 1 children and supplies no
cumulative dispatcher or raw codec. Source correspondence here is a
transcription over the typed domain. The Lean witness theorems check the
typed results in the kernel. [Level 8 dispatcher][level8] ·
[Level 9 rule][urewrite] · [Level 10 plan][crewrite] · [Waterfall builder][waterfall] ·
[Level 11 dispatcher][level11] · [Restricted Level 8 port][level8-pr] · [Structural staging guide][staging]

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

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.Level11.Tests'
lake env leanchecker --fresh Silmaril.Logic.Milawa.Level11.Tests
```

The regression module exercises a goal-changing history that combines both
generalizations, cleanup and a world step. It also checks reordered or
invalid children, wrong claims, unsupported cleanup discharge, lambda
scope, world lookup order and the arity and environment checks. It prints
the axiom dependencies of the public contracts.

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
