# Milawa Levels 9–10 typed compiler integration

The local compilers use the shared Level 8 ordered CCStep and trace
compiler and the shared world predicates. The source pin is ACL2 8.7
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Earlier source contracts and digests](milawa-levels-9-10.md) ·
[Typed world predicates](milawa-world.md) ·
[Milawa license notice](../../../NOTICES/milawa/LICENSE.md)

## Builder sufficiency

`candidateCcsteps_of_guard` and its contradiction-head counterpart expose
the existing Level 8 proof before the final tree check. They prove that
the candidate function produces an appeal accepted by Level 1 at the
exact original goal. The hypotheses are the typed source guard, primitive
arities, exact recipe facts and checked children in the same context.
Neither local builder calls `RuleAppeal.lower` or rechecks its output.
The typed record can also be supplied as formulas and predecessor
derivations at the Level 10 boundary. `buildRecord_from_claims`
constructs the ordered checked children and then the original-goal appeal.

## Level 9 forward transport

`Level9.Typed.prepare` checks the local source fields through
`sourceResidual`, including the source-order residual and first matching
live world. It computes the pinned unconditional traces for variables
and unary identity lambdas with variable actuals. A zero budget or a
variable produces FAIL. With budget and beta enabled, the lambda trace is
argument congruence, then beta, then the recursive FAIL on the actual
variable. This final node is present in ONCE mode too.
`slowTrace_witness` uses `Trace.compile_accepted` with an empty forced list.
[Unconditional term branches][urewrite] · [World builder][world-bldr]

The Level 9 caller still supplies the sole **forward-order** residual.
`reverseResidual_ok` proves that the propositional regrouping produces
the exact reverse residual, including repeated positions. For the clause
proof the adapter uses typed WEAKENING to give each empty-box trace the
current todo/done context. The CCSteps then unwind in reverse order.
The adapter checks both forward endpoint vectors, the projected reverse
premise and the exact original clause before invoking
`candidateCcsteps_of_guard`. The proof construction is an alternate
Level 1 lowering of the source clause builder.
[Source clause builder][clause-bldr]

## Level 10 reverse records and forcing

`recomputedBatch` resolves the first world at the requested index after
checking each supplied world's shape, arities and theorem environment. With
the four assumption-database flags disabled, it recomputes variables,
unary identity beta redexes, quoted T and applications of the selected
outside IFF rule. `recordShape` checks the exact todo and done lists in
processing order. An open step prepends the RHS to done. A closed step
terminates the record and may retain an unprocessed todo suffix in its
hypbox. The resulting steps travel in reverse order to the compiler.
[Source sweep][sweep] · [CCStep goal projections][ccsteps]

The rule branch uses the first named theory and first OUTSIDE bucket at
the matching root. It requires a singleton IFF rule with an exact call
pattern over distinct variable actuals, no syntax restrictions or
critical hypotheses, and weak or strong variable hypotheses from the
actuals. The RHS is one of the variables or quoted T. With forcing on
and both limits zero, each hypothesis gets the rewriter's empty-box
variable FAIL, WEAKENING into its current box, and TRANSITIVITY with
FORCE. The slow record includes this exact trace via `forcedVariableRule`.
A repeated variable hypothesis reuses the same cached trace and retains
its position. `variableForces_ordered` proves the force vector before
deduplication. [Outside-rule selection][outside] · [Zero-backchain relief][relief] ·
[Weakening constructor][weakening] · [Relief cache][cache]

Fast plans check the projected closure, clause-prime and ordered forced
list. Slow plans also compare the stored reverse record, including rule,
substitution and ordered hypotheses, against the recomputed record.
The typed slow projection covers the four ordinary trace constructors
and the exact `forcedVariableRule` constructor. The direct FORCE-leaf
record used by the earlier singleton adapter has a separate constructor.
[Fast accumulator and projections][fast-sweep] · [Source plan recomputation][plan-check]

`ordered_of_recordGuard` and `split_of_recordGuard` identify the exact
child vector and the two roles. An open head takes the right-associated
reverse clause-prime first. A closed head takes no residual. The rest of
the vector is the last-occurrence-deduplicated forced goals in builder
order. The compiler searches this segment for proofs of the original
occurrences. Fixtures exercise multiple live rule applications with
nonempty hypboxes, early closure, retention of earlier forces at closure,
and supplied IF/FORCE steps. Reordered children, reordered tail steps
and a spurious closed residual fail the corresponding guards.
[Forced collection][forced] · [Exact source child vector][plan-guard]

## Remaining live recomputation and wrapper handoff

General live `RW.CREWRITE-TAKE-STEP` and `RW.CREWRITE-CLAUSE-AUX` still
need the `RW.ASSUME-LEFT-LIST` and `RW.ASSUME-RIGHT-LIST` assumption
database and contradiction producer. The general rule path still needs
the theory tree search, ordered rule and sigma trials, cache, and
hypothesis relief with positive backchain budgets from
`RW.CREWRITE-TRY-RULE` through `RW.CREWRITE-RELIEVE-HYP`.
Level 8 already checks and compiles `CREWRITE-RULE` with the rule,
substitution and ordered hypothesis traces. A broader producer needs a
proof that it emits those guarded traces with the required recipe facts,
and that its fast summary and slow record agree at the same source
projections. Definition-backed evaluation also needs correspondence
between the selected world's definition spine and the context used by
the Level 8 evaluator. [Rule trace compiler][rule-compiler]

The separate [#7087 wrapper][wrapper] takes worlds, ambient arities,
goal, and ordered child claims. `recordClaimsGuard` and
`buildRecord_from_claims` cover the Level 10 ordered-record boundary
when the live context, record and recipe facts are available. The hook
still needs a concrete plan producer and a proof that the wrapper's
registered facts and selected world supply those recipe requirements.
The Level 9 adapter takes its existing local appeal and a checked
forward residual. A formula-only wrapper specialization still needs a
projection from the wrapper guard and child derivations to that input.

At Level 11 the forced formulas under nonempty hypboxes can be
disjunctions. Callers supplying clauses need the general
`CLAUSE.PROVE-ARBITRARY-FORMULAS-FROM-THEIR-CLAUSES` bridge for this
vector. The existing atomic bridge handles the empty-hypbox case.
[CREWRITE-FIRST caller][first] · [CREWRITE-ALL caller][all]

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level8.Tests +Silmaril.Logic.Milawa.Level8.RuleTrace.IntegrationTests +Silmaril.Logic.Milawa.Level10.Tests +Silmaril.Logic.Milawa.Level10.Special.Tests +Silmaril.Logic.Milawa.Level10.Typed.Tests +Silmaril.Logic.Milawa.Level10.Typed.ForcedTests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level10/Typed/Tests.lean
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level10/Typed/ForcedTests.lean
```

[wrapper]: https://github.com/hiloopai/silmaril-lean/pull/7087
[urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite.lisp#L46-L147
[world-bldr]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L225-L249
[clause-bldr]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite-clause.lisp#L45-L61
[sweep]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite-clause.lisp#L118-L242
[ccsteps]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L440-L510
[forced]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L573-L615
[plan-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L873-L900
[relief]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L493-L709
[outside]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L338-L372
[weakening]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-builders.lisp#L816-L827
[cache]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/cachep.lisp#L742-L761
[fast-sweep]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-crewrite-clause.lisp#L477-L554
[rule-compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp#L783-L816
[plan-check]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L154-L232
[first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-first.lisp#L176-L196
[all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-all.lisp#L176-L188
