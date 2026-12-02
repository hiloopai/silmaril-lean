# Milawa live rewriting at Levels 9 and 10

The live producers use the shared typed world validator and Level 8 trace
compiler. The source is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The correspondence is at the
level of decoded Milawa terms, rules and records.
[World predicates](milawa-world.md) · [Ordered compiler](milawa-levels-9-10-typed-compiler.md) ·
[Milawa notice](../../NOTICES/milawa/LICENSE.md) · [Additional ancestor-order notice](../../NOTICES/milawa/ACL2-ancestor-order.md)

## Selection and backchaining

`World.resolve` validates all supplied worlds and selects the first index.
`World.theory` keeps first named-theory lookup. `lookupRuleMap` follows the
source's binary search in the name-only symbol domain, even when the
validated tree is unordered. Each OUTSIDE or INSIDE lookup takes the first
bucket binding. `matchSigmas` runs Level 8's PATMATCH at the compatible
EQUAL or IFF mode. `candidateSigmas` visits critical hypotheses and
true terms in source order, conses distinct exact substitutions, and
tries the commuted EQUAL and IFF patterns after the direct pass. The
standalone recurrence accepts a true-term list. The live core calls it
with the empty list on each supported ordinary step.
[Theory lookup][theory] · [Pattern matching][patmatch] · [Free-variable matching][match-free]

`tryRules` and `trySigmas` stop at the first success. A failed attempt
passes the updated cache to the next attempt. The outer option gates an
unsupported branch before any later candidate can be chosen. The lemma
`tryRules_miss` exposes the cache and limited-flag rule for combining
failures. `trySigmas_hit` identifies the successful application and all
children in order. A syntactically matched rule with a pending nonempty
restriction reaches the scope gate.
[Candidate trials][trials] · [Syntax restrictions][syntax]

`relieveHyp` tries cache, ground evaluation, zero-budget unconditional
relief, ancestor cutoff and positive-budget backchaining in source order
on the empty assumption database path. A negative cached or evaluated
result permits only strong force. The positive-budget recursive branch
honors the per-hypothesis cap and restores the original cache block bit.
The cache separates EQUAL and IFF and permits constant writes while
blocked. Repeated hypotheses retain every trace position and can use
forces cached by an earlier failed candidate. The recursive calls use
source rewrite and backchain budgets, justified by a lexicographic
termination measure with a phase and structural size.
[Relief recurrence][relief] · [Cache lookup and update][cache] ·
[Ancestor check][ancestors] · [Heuristic term comparison][worse]

## Live records and checked builders

- Level 9 computes forward traces for variables, quotes, generic calls and
  applied lambdas. It uses ordered unconditional rule search, ground
  evaluation, congruence and beta. The builder guard compares the exact
  forward result and single forward child formula. `build_from_claims`
  proves the transport to the reverse CCStep premise and returns a
  checked Level 1 witness at the original clause. The reverse CCStep proof
  path requires a residual through every position.
- Level 10 computes the reverse CCStep record for quotes, variables,
  lambdas and generic calls with both outside and inside rules. The sweep
  preserves the source todo and done lists, stops at closure, and retains
  earlier forced formulas. `compute_spec` ties the record to the selected
  live world and proves that a stored slow record decodes to that exact
  sequence, including rule, sigma and child order. The fast form checks
  the projected flag, prime and last-occurrence-deduplicated forced list.
- `Level10.Live.record_of_guard` exposes the guarded computed record.
  `ordered_of_guard` supplies the optional residual first and the exact
  forced formulas following it. `build_from_claims` takes same-context
  derivations, primitive arities and `BuildFacts` for the computed record.
  It constructs the ordered children and a checked Level 1 witness for a
  rewrite or contradiction head before any output recheck.

[Unconditional core][urewrite] · [Conditional core][crewrite] ·
[Clause sweep][sweep] · [Fast projections][fast] · [Plan guard][plan]

`assumptionContradiction` visits the reversed todo suffix before the
reversed done list, as in the two tail-first source folds. It computes
all four initial eqtrace constructors. An empty database stays empty when
there are no seeds, including with enabled flags. A first extension with
a single immediately contradictory seed gives the exact contradiction
leaf. The source retains that witness through later extensions.
Other nonempty extensions are gated before rewriting.
[Assumption folds][assms] · [Initial insertion and retained contradiction][extend]

`definitionSpine_iff` identifies exact equality of the ordered definition
lists, including shadowed definitions. `definitionsGuard_of_world`
transports the selected world's shape, arity and axiom-membership checks
to the Level 8 evaluator. Ground evaluation preserves `depth`, first
lookup and `noexec`. The live nonquoted evaluator requires this spine
correspondence, so a world with a different definition table cannot
silently use the ambient one.
[Ground trace construction][ground] · [Generic evaluator][evaluator]

## Remaining source recurrences

- General assumptions need `RW.EQSETS-EXTEND`, `RW.EQSET-EXTEND`,
  `RW.JOIN-EQSETS`, `RW.FIND-CONTRADICTION-IN-EQSET-LIST` after joins,
  true-term reconstruction from the equal-NIL row, and
  `RW.TRY-EQUIV-DATABASE`. Those results supply the typed ASSUMPTIONS
  trace and the true terms passed to `candidateSigmas`. The Level 8
  contradiction compiler can consume the remaining EqTrace constructors
  once the live producer generates them.
- Nonempty rule restrictions need `RW.EXTEND-GROUNDING-SIGMA` and
  `REWRITE.SYNTAXP-EVALUATOR`, including the source distinction between a
  false result and an unevaluable restriction. UREWRITE's IF and CREWRITE's
  IF and NOT recurrences remain gated. Conditional IF also needs
  branch-local assumptions and fresh caches.
- The Level 9 proof path for a source residual containing an obvious term
  needs the source unconditional clause builder's literal transport.
  Evaluating against a different selected-world definition spine needs
  a transport theorem from its evaluator context to the live compiler
  context. Raw source record decoding and full fast evaluator
  correspondence remain separate from the typed projection.
- The wrapper should project its live context and registered facts to
  primitive arities and the computed record's recipe facts. Level 11 can
  supply the forced formula derivations from its ordered clause bridge,
  including a forced disjunction under a nonempty hypbox.

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.World.Tests +Silmaril.Logic.Milawa.Level8.RuleTrace.IntegrationTests +Silmaril.Logic.Milawa.Level8.EqTrace.CcStepTests +Silmaril.Logic.Milawa.Level10.Typed.Tests +Silmaril.Logic.Milawa.Level10.Typed.ForcedTests +Silmaril.Logic.Milawa.Level10.Live.Tests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level10/Live/Tests.lean
```

| Source path under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `rewrite/crewrite.lisp` | `0fbcba7b2e7c2fe24c5653fb93b5cd64d57dea0444905d6181ae9e3edf87e512` |
| `rewrite/urewrite.lisp` | `33ec2f51fded67a3b253a0719de3082b7158443cfd65cd7d6507eb8174edb9b8` |
| `rewrite/match-free.lisp` | `fee226e909049779036e3448405549fa752c82d8e13b1acad408e484f31e453c` |
| `rewrite/ancestors.lisp` | `7a0ef2c336fb301e90bec3213eaa7da2ac3360c284c0ea2106e1060ac76c609b` |
| `rewrite/worse-termp.lisp` | `973bd39c9e6dc86f67207d0f56654c51ce24d7c4838b837a9569b3682b22b082` |
| `rewrite/assms/assmsp.lisp` | `d834233c082cb974ae9cd3aa040c14f1e01176b9a9087df37b4ac912890c2f5a` |
| `rewrite/assms/add-equality.lisp` | `5c8438ddef7c1df5ad5f0a9fa4e671f606a107b62df0e2483f9b44486ea7111a` |

[theory]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/theoryp.lisp#L594-L617
[patmatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/patmatch-term.lisp#L40-L111
[match-free]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/match-free.lisp#L198-L422
[trials]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L493-L558
[syntax]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/controlp.lisp#L291-L329
[relief]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L560-L713
[cache]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/cachep.lisp#L742-L840
[ancestors]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ancestors.lisp#L147-L231
[worse]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/worse-termp.lisp#L93-L341
[urewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite.lisp#L46-L147
[crewrite]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L249-L491
[sweep]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite-clause.lisp#L118-L242
[fast]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-crewrite-clause.lisp#L477-L554
[plan]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/crewrite-world.lisp#L873-L900
[assms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/assmsp.lisp#L643-L740
[extend]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/add-equality.lisp#L845-L875
[ground]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-builders.lisp#L588-L604
[evaluator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/evaluator.lisp#L64-L153
