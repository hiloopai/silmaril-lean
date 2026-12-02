# Milawa Levels 9–10 typed compiler integration

This topic joins the local compiler in [#7040][local] at
`a09776e114e240be39f4f7b9a3cda011dcc855c8` to the Level 8 compiler in
[#7077][level8] at `f82918f7260eb4377ef784c1c954f4faed1a06ce`. The
dependency branch contains both pins. The integration changes are separate
commits. The [world interface][world] comes from landed #7045. The source pin
is ACL2 8.7 `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Earlier source contracts and digests](milawa-levels-9-10.md)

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

`recomputedBatch` uses the local world rewriter's checked original
inputs, fast summary or exact slow records for the existing variable/beta
and quoted-T-prefix cases. It projects the shared trace constructors in
place, preserving the reverse CCStep vector. `recordShape` also serves
supplied typed records. It checks the exact todo and done lists in
processing order. An open step adds the RHS to the front of done. A closed
step must terminate the record and may retain an unprocessed todo suffix
in its hypbox. The projected prime must equal the declared term list.
[Source sweep][sweep] · [CCStep goal projections][ccsteps]

`ordered_of_recordGuard` and `split_of_recordGuard` identify the exact
child vector and the two roles. An open head takes the right-associated
reverse clause-prime first. A closed head takes no residual. The rest of
the vector is the last-occurrence-deduplicated forced goals in builder
order. The underlying compiler searches only this segment for proofs of
the original occurrences. Typed tests compile an open mixed plan with
two nonempty-hypbox forces and a residual, and a closed plan whose
ordinary intervening step unwinds before an earlier forcing step.
The closed fixture has an unprocessed suffix. Reordered children,
tail steps and a spurious closed residual fail the corresponding guards.
[Forced collection][forced] · [Exact source child vector][plan-guard]

## Remaining live recomputation and wrapper handoff

The nonempty-hypbox forcing fixtures begin with typed records. The general
live Level 10 rewriter must still implement `RW.CREWRITE-TAKE-STEP` and
`RW.CREWRITE-CLAUSE-AUX` over the selected world, including
`RW.ASSUME-LEFT-LIST`, `RW.ASSUME-RIGHT-LIST` and their contradiction
evidence. The forcing branch needs `RW.CREWRITE-TRY-RULE` through
`RW.CREWRITE-RELIEVE-HYP` and the `CREWRITE-RULE` trace constructor and
compiler. The trace interface must retain the selected rule, exact
substitution and ordered checked hypothesis traces under the shared
hypbox. The missing theorem is guard-to-witness sufficiency for that
constructor, including the disjoined rule-instance recipe.
[Source conditional selection and force][relief] · [Rule trace compiler][rule-compiler]

To connect a broader plan producer, the slow check needs exact equality
with its recomputed CCStep list. The fast check needs the corresponding
proved flag, clause-prime and forced list with the source dedup order.
Both need a proof that the reconstructed record has the typed guard and
recipe facts in the live context. Definition-backed evaluation also
needs correspondence between the selected world's definition spine and
the context used by the Level 8 evaluator. The specialized #7040 forced
rule recipes remain available through their current path. Their rule
records cannot yet be translated to #7077. [Source plan recomputation][plan-check]

The separate [#7087 wrapper][wrapper] takes worlds, ambient arities,
goal, and ordered child claims. `recordClaimsGuard` and
`buildRecord_from_claims` cover the Level 10 ordered-record boundary
when the live context, record and recipe facts are available. The hook
still needs a concrete plan producer and a proof that the wrapper's
registered facts and selected world supply those recipe requirements.
The Level 9 adapter takes its existing local appeal and a checked
forward residual. A formula-only wrapper specialization still needs a
projection from the wrapper guard and child derivations to that input.

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level8.Tests +Silmaril.Logic.Milawa.Level10.Tests +Silmaril.Logic.Milawa.Level10.Special.Tests +Silmaril.Logic.Milawa.Level10.Typed.Tests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level10/Typed/Tests.lean
```

[local]: https://github.com/hiloopai/silmaril-lean/pull/7040
[level8]: https://github.com/hiloopai/silmaril-lean/pull/7077
[world]: https://github.com/hiloopai/silmaril-lean/pull/7045
[wrapper]: https://github.com/hiloopai/silmaril-lean/pull/7087
[urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite.lisp#L46-L147
[world-bldr]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/rewrite-world.lisp#L225-L249
[clause-bldr]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite-clause.lisp#L45-L61
[sweep]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite-clause.lisp#L118-L242
[ccsteps]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L440-L510
[forced]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L573-L615
[plan-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L873-L900
[relief]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L493-L709
[rule-compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp#L783-L816
[plan-check]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L154-L232
