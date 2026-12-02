# Milawa world-based clause rewriting

The typed gates for Levels 9 and 10 import the [Level 1 witness core](milawa-level1.md).
They rebuild plans from a supplied world and context. The open fragment
covers variables and unary identity lambdas applied to variables. The actual
is unchanged and bypasses ground evaluation. The source beta mode governs
whether the lambda is replaced by its actual. Level 10 also covers two
closed singleton branches.

## World lookup and validation

`World.resolve` checks the world list against the live context and returns the
first match for the natural index. The named control uses the first match in
the theory alist and defaults to the empty theory on a miss. Every theory tree
in the list is checked, including duplicate and unused bindings. The
[shared world interface](milawa-world.md) checks each rule's shape,
arities and exact theorem-table formula, and each definition's shape,
arities and exact axiom membership. The world checks are part of the enclosing gate. The local
source `*-okp` predicates receive worlds whose basic shape is already established.
[World shape, arities, environment and lookup][world] · [Theory shape][theory] ·
[Definition recognizer][definition] · [Rule shape and arities][rule] · [Rule clause][rule-clause] · [Rule environment][rule-env] ·
[Named control][control]

The variable and identity-lambda branches use the world index, beta mode
and rewrite limits. The shared world carries the named theory and
definitions needed by the named-call and ground-evaluation branches.

## Source guards and compiler

| Rule | Source-field gate | Ordered proof construction |
| --- | --- | --- |
| `RW.WORLD-UREWRITE-LIST-BLDR` | Resolve the live world, check a nonempty source clause and its arities, and compute the ordered result with the world's beta mode and unconditional budget. Compare both clause formulas and the one child conclusion exactly. A zero budget returns the original literals. | Start with the forward-order residual. Move its heads into the done list, then traverse the resulting positions backwards, replacing each changed literal at its exact position. [Local guard][world-urewrite] · [Variable and lambda branches][urewrite] · [Fast RHS correspondence][fast-urewrite] · [Clause builder][urewrite-builder] |
| `RW.CREWRITE-CLAUSE-PLAN-COMPILER`, open | Resolve the live world with the four assumption-database flags disabled. Recompute the open clause in reverse accumulation order and check the empty forced-goal list. | Consume the exact right-associated reverse-order clause-prime and unwind the CCSteps in builder order. [Plan checks][plan] · [CCStep projections][ccsteps] |
| `RW.CREWRITE-CLAUSE-PLAN-COMPILER`, closed | Require a nil clause-prime. Recompute the singleton quoted-T branch or the supported forced rule, and compare the exact deduplicated forced vector. | Start with the forced segment and no residual. A quoted-T singleton uses the exact source axiom. The forced rule restores hypothesis occurrences, discharges the checked theorem clause, and derives the original literal. [Local guard][plan-guard] · [Low compiler][plan-builder] |

Both Level 10 branches compare the exact recomputed records in the slow
case. Fast plans check the result summary and reconstruct those records
for compilation.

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

The open compilers use the stronger unconditional equality at each changed
position. They emit the exact Level 1 beta appeal and instantiate
`THEOREM-SUBSTITUTE-INTO-NOT-PEQUAL`. The remaining proof steps use the
Level 1 propositional rules. This gives the same source goal through an
alternate proof tree. `compile_rewrite` proves the exact residual-to-root
transformation for each recomputed result. Level 9's `accepts_of_sourceGuard` and Level 10's
`accepts_of_sourceOpenGuard` prove witness generation for their open inputs
given checked children and the exact theorem-table entry. `accepts_iff` exposes the executable criterion
using successful witness generation, and `ruleLevel_contract` yields
`Level1.Derives` in that same context. [Exact theorem clause][substitution] ·
[Source propositional builders][prop]

## Closed Level 10 and the Level 11 caller

The singleton forced branch selects the first named theory and first
`OUTSIDE` bucket. It admits a single IFF rule whose LHS matches the
named call exactly, with distinct variable arguments, and whose RHS is
quoted T. The rule has no syntax restrictions or critical hypotheses.
The hypothesis terms are variables from the argument list with weak or
strong forcing. The original clause is a singleton, so its hypbox is
empty. Zero backchain and rewrite limits select the source's variable
urewrite and force path and stop after the outside rule succeeds.
Slow records preserve the ordered identity substitution from
`logic.patmatch` and the full sequence of FORCE leaves.
[Conditional rule selection and hyp relief][crewrite-force] · [Pattern matching][patmatch] ·
[Rule trace][rule-trace] · [Force trace][force-trace]

`PlanPremises.bind_exact` checks the exact optional residual and forced
child vector. `bind_spec` certifies the two roles and their original
concatenation. `restoreForced_ok` restores the per-hypothesis sequence
from the last-occurrence-deduplicated child vector. The checked forced
compiler uses the selected rule's exact theorem clause,
`RW.CREWRITE-RULE-LEMMA`, and `THEOREM-IFF-T-WHEN-NIL`. The quoted-T
branch uses `AXIOM-T-NOT-NIL`. These are explicit live context checks.
[Forced collection and order][ccstep-forced] · [Rule compiler][rule-compiler] ·
[Quoted T axiom][truth-axiom]

For `CREWRITE-FIRST`, Level 11 first takes the residual when present,
passes the untouched tail through, and converts the trailing forced
clauses. For `CREWRITE-ALL`, it takes the residuals in plan order and
then the globally last-occurrence-deduplicated forced clauses. In the
implemented closed case all forced formulas are atomic PEQUAL.
`atomicForcedClause` projects the exact singleton EQUAL clause for
each one. `lowerAtomicForcedList` consumes those clause proofs in
lockstep and checks the rebuilt formula proofs using the pinned
`AXIOM-EQUAL-WHEN-DIFF` clause. Its specification proves the exact input clause and output formula
vectors and that every output proof checks in the same context.
The Level 11 tactic still supplies the goal partition and the
projection from shared forced proofs to each plan.
[First tactic compiler][crewrite-first] · [All tactic compiler][crewrite-all] ·
[Source clause proof bridge][formula-clause] · [Atomic formula compiler][formula-comp]

## Level 8 handoff

A shared trace adapter needs ordered hypboxes, endpoints, IFF flags,
method, ordered subtraces and exact extras. It must lower the exact
source trace conclusion, with the hypbox as a common disjunct when
present. The Level 8 draft supplies leaf FAIL, BETA-REDUCTION and
FORCE. LAMBDA-EQUIV-BY-ARGS, TRANSITIVITY and general CREWRITE-RULE
composition are needed to consume the full records here through the
generic trace compiler. The generic CREWRITE-RULE path needs exact
rule instantiation, the disjoined rule lemma and ordered subtrace proofs.
[Level 8 draft][level8] · [Trace check and compiler][trace-check] ·
[Disjoined rule compiler][rule-compiler]

The shared CCStep-list adapter needs optional residual and exact ordered
forced children. It should expose closed head compilation and the
`originalGoal` and `resultGoal` formula layouts in builder order.
`RewindChain` gives the beta case. The general ports still need
arbitrary rule matches, nonempty-hypbox forcing, plans with both a
residual and forces, multi-step closed plans, contradictions,
ground evaluation, failed plans, the non-atomic formula-to-clause bridge,
raw codecs, and cumulative dispatcher integration.
[CCStep builder][ccstep-builder] · [Plan child vector][plan-guard]

## Verification

Run the normal test modules on the pinned Lean nightly.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.World.Tests +Silmaril.Logic.Milawa.Level10.Tests +Silmaril.Logic.Milawa.Level10.Closed.Tests'
lake env leanchecker Silmaril.Logic.Milawa
lake env leanchecker Silmaril.Proofs.Logic.Milawa
```

The test module checks changed literals on both ends and in the middle of a
clause, a singleton, exact slow traces, first-match world and theory lookup,
invalid live definitions and rules, incorrect clause or child order, and a
source-positive input with a missing witness fact. The closed test covers fast
and slow plans, duplicate forced occurrences, a malformed slow substitution,
and a caller that starts with the ordered forced clause proofs. The suites
audit the public theorems' axiom dependencies.

## Source pin

ACL2 8.7 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204` under
`books/projects/milawa/ACL2`. [License notice](../../NOTICES/milawa/LICENSE.md)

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
[crewrite-force]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L493-L653
[patmatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/patmatch-term.lisp#L58-L88
[rule-trace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-builders.lisp#L535-L557
[force-trace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-builders.lisp#L713-L716
[ccstep-forced]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L573-L615
[rule-compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp#L61-L92
[truth-axiom]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/axioms.lisp#L50-L59
[crewrite-first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-first.lisp#L162-L190
[crewrite-all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-all.lisp#L145-L192
[formula-clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/compiler.lisp#L70-L80
[formula-comp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/formula-compiler.lisp#L185-L192
