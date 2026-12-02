# Milawa world-based clause rewriting

The typed gates for Levels 9 and 10 import the [Level 1 witness core](milawa-level1.md).
They rebuild the residual clause from a supplied world and context. The supported
terms are variables and unary identity lambdas applied to variables. The lambda
actual is unchanged in both rewriters, and it bypasses ground evaluation. The
source's beta mode governs whether the lambda is replaced by its actual.

## World lookup and validation

`World.resolve` checks the world list against the live context and returns the
first match for the natural index. The named control uses the first match in
the theory alist and defaults to the empty theory on a miss. Every theory tree
in the list is checked, including duplicate and unused bindings. The projected
world type admits source rules with empty hypotheses, syntax restrictions,
and critical hypotheses. It checks the rule terms and equivalence arity,
the leading-symbol bucket, and the exact rule clause in the theorem table.
It checks each definition's formals, body scope, arities, and exact equation
in the axiom table. The world checks are part of the enclosing gate. The local
source `*-okp` predicates receive worlds whose basic shape is already established.
[World shape, arities, environment and lookup][world] · [Theory shape][theory] ·
[Definition recognizer][definition] · [Rule shape and arities][rule] · [Rule clause][rule-clause] · [Rule environment][rule-env] ·
[Named control][control]

Named theories and definitions are carried through the control projection.
This term fragment reaches neither the named-call rule search nor the ground
evaluator. The world index, beta mode and the applicable rewrite controls
determine the observed branches.

## Source guards and compiler

| Rule | Source-field gate | Ordered proof construction |
| --- | --- | --- |
| `RW.WORLD-UREWRITE-LIST-BLDR` | Resolve the live world, check a nonempty source clause and its arities, and compute the ordered result with the world's beta mode and unconditional budget. Compare both clause formulas and the one child conclusion exactly. A zero budget returns the original literals. | Start with the forward-order residual. Move its heads into the done list, then traverse the resulting positions backwards, replacing each changed literal at its exact position. [Local guard][world-urewrite] · [Variable and lambda branches][urewrite] · [Fast RHS correspondence][fast-urewrite] · [Clause builder][urewrite-builder] |
| `RW.CREWRITE-CLAUSE-PLAN-COMPILER` | Resolve the live world with the four assumption-database flags disabled. Recompute the open clause in reverse accumulation order and check the empty forced-goal list. A slow plan must match the full recomputed CCStep list, including ordered hypboxes, trace methods, flags, endpoints and subtraces. A fast plan checks the summary and reconstructs the same steps for compilation. | The exact premise is the right-associated reverse-order clause-prime. Unwind the steps from the end of the source clause to the start, checking each input formula against the step's result projection. [Plan checks][plan] · [Local guard][plan-guard] · [Low compiler][plan-builder] · [CCStep projections][ccsteps] |

For conditional rewriting, the disabled hypothesis controls keep the equality
database empty, and the left and right hypothesis lists still record todo and
done. A variable emits `FAIL`. The lambda emits `LAMBDA-EQUIV-BY-ARGS` on
its one unchanged argument, composes with `BETA-REDUCTION` when enabled,
then composes with a variable `FAIL` if the mode is other than `ONCE` and the
recursive limit is positive. This nesting matters for slow equality.
The pinned wrapper ignores `rwn`. None of these branches produces a forced
goal or an obvious literal. [Hypothesis lists][hypotheses] ·
[Equality database extension][eqdb] · [Conditional core][crewrite] · [Conditional wrapper][crewrite-wrapper] ·
[Trace constructors][trace-builders] · [Clause sweep][sweep] ·
[Fast clause accumulation][fast-crewrite]

Both compilers can use the stronger unconditional equality at each changed
position. They emit the exact Level 1 beta appeal and instantiate
`THEOREM-SUBSTITUTE-INTO-NOT-PEQUAL`. The remaining proof steps use the
Level 1 propositional rules. This gives the same source goal through an
alternate proof tree. `compile_rewrite` proves the exact residual-to-root
transformation for each recomputed result. `accepts_of_sourceGuard` proves
that a source-positive input with checked children and the exact theorem-table
entry has a checked witness. `accepts_iff` exposes the executable criterion
using successful witness generation, and `ruleLevel_contract` yields
`Level1.Derives` in that same context. [Exact theorem clause][substitution] ·
[Source propositional builders][prop]

## Interfaces for predecessor integration

- A shared trace adapter needs the ordered hypbox, lhs, rhs, IFF flag,
  method, and ordered subtraces. The scoped slow plans have NIL extras. The
  expected trace witness is the exact IFF formula, with the left and right
  hypbox clause grouped as the common disjunct when present. It must check
  in the live Level 1 context. Level 8's current draft handles the leaf
  `FAIL`, `BETA-REDUCTION`, and `FORCE` cases. The compositional methods
  `LAMBDA-EQUIV-BY-ARGS` and `TRANSITIVITY` are the next trace boundary for
  sharing these slow records with its compiler. [Level 8 draft][level8] ·
  [Trace check and compiler][trace-check]
- `ClauseRewrite.Transition` exposes the precise `originalGoal` and
  `resultGoal` layouts. `RewindChain` connects those formulas in builder
  order. The generalized CCStep witness path needs optional residual and
  ordered forced children, with the per-step forced occurrences recoverable
  from the source's last-occurrence deduplication. Level 10's
  `orderedPremises` places the residual before that list. The current
  executable gate covers the empty forced list and a present residual.
  [CCStep builder][ccstep-builder] · [Plan child vector][plan-guard]
- Named calls, recursive lambda terms, definition-backed evaluation, enabled
  conditional assumptions, forced goals, and closed or failed plans are
  outside the implemented fragment. Remaining work also includes full rule
  and world codecs, correspondence with the serialized dispatcher, and
  integration into the cumulative predecessor levels.

## Verification

Run the normal test modules on the pinned Lean nightly.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.Level10.Tests'
lake env leanchecker Silmaril.Logic.Milawa
lake env leanchecker Silmaril.Proofs.Logic.Milawa
```

The test module checks changed literals on both ends and in the middle of a
clause, a singleton, exact slow traces, first-match world and theory lookup,
invalid live definitions and rules, incorrect clause or child order, and a
source-positive input with a missing witness fact. It audits the public
theorems' axiom dependencies.

## Source pin

ACL2 8.7 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204` under
`books/projects/milawa/ACL2`. [License notice](../../NOTICES/Milawa)

| File | SHA-256 |
| --- | --- |
| `tactics/worldp.lisp` | `35365551ce5e4e72e1550f8f161dde5e59b3c8eccec0276e70898bb09f6301bd` |
| `tactics/rewrite-world.lisp` | `96a5bd4125488af598b257ebe6dcac1e00dcfe31b2923ab8c99ff230332bc473` |
| `tactics/crewrite-world.lisp` | `ab18b45517f36d1b541803d65dc4e0fa3bfb4aad224893b52f1623ae31f90303` |
| `rewrite/urewrite.lisp` | `33ec2f51fded67a3b253a0719de3082b7158443cfd65cd7d6507eb8174edb9b8` |
| `rewrite/crewrite.lisp` | `0fbcba7b2e7c2fe24c5653fb93b5cd64d57dea0444905d6181ae9e3edf87e512` |
| `rewrite/crewrite-clause.lisp` | `c66e05cce29e7e52940ae2ae0eb80b8f95309d6b8764d6589c09d7b95052cf31` |
| `rewrite/ccsteps.lisp` | `37b0448054184950d940c490d8c825509db34b9c5b45da8940d8917fdc246e18` |
| `build/pequal.lisp` | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |

[world]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L46-L283
[theory]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/theoryp.lisp#L142-L239
[definition]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/definitions.lisp#L42-L64
[rule]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L153-L193
[control]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L71-L83
[world-urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L316-L357
[urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite.lisp#L46-L147
[fast-urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-urewrite.lisp#L85-L135
[urewrite-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite-clause.lisp#L45-L61
[plan]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L154-L239
[plan-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L873-L900
[plan-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L273-L308
[ccsteps]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L440-L510
[hypotheses]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/assmsp.lisp#L509-L705
[eqdb]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/add-equality.lisp#L845-L876
[crewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L248-L473
[trace-builders]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-builders.lisp#L145-L495
[sweep]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite-clause.lisp#L118-L242
[fast-crewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-crewrite-clause.lisp#L477-L556
[substitution]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L112-L136
[prop]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L42-L85
[trace-check]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-compiler.lisp#L335-L408
[ccstep-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L1055-L1239
[level8]: https://github.com/hiloopai/silmaril-lean/pull/7023
[rule-clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L263-L280
[rule-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L368-L371
[crewrite-wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L2613-L2632
