# Milawa live rewriting at Levels 9 and 10

The live producers use the shared typed world validator and Level 8 trace
compiler. The source is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The correspondence is at the
level of decoded Milawa terms, rules and records.
[World predicates](milawa-world.md) · [Ordered compiler](milawa-levels-9-10-typed-compiler.md) ·
[Milawa notice](../../../NOTICES/milawa/LICENSE.md) · [Additional ancestor-order notice](../../../NOTICES/milawa/ACL2-ancestor-order.md)

## Selection and backchaining

`World.resolve` validates all supplied worlds and selects the first index.
`World.theory` keeps first named-theory lookup. `lookupRuleMap` follows the
source's binary search in the name-only symbol domain, even when the
validated tree is unordered. Each OUTSIDE or INSIDE lookup takes the first
bucket binding. `matchSigmas` runs Level 8's PATMATCH at the compatible
EQUAL or IFF mode. `candidateSigmas` visits critical hypotheses and
true terms in source order, conses distinct exact substitutions, and
tries the commuted EQUAL and IFF patterns after the direct pass. The
live core obtains that list from the computed EQUAL database. Its order
feeds directly into the substitution accumulator.
[Theory lookup][theory] · [Pattern matching][patmatch] · [Free-variable matching][match-free]

`tryRules` and `trySigmas` stop at the first success. A failed attempt
passes the updated cache to the next attempt. The outer option gates an
unsupported branch before any later candidate can be chosen. The lemma
`tryRules_miss` exposes the cache and limited-flag rule for combining
failures. `trySigmas_syntaxHit` identifies the successful application and
its ordered hypothesis traces after the syntax check.
[Candidate trials][trials] · [Syntax restrictions][syntax]

`relieveHyp` tries cache, ground evaluation, zero-budget unconditional
relief, ancestor cutoff and positive-budget backchaining in source order
with the computed database lookup between ground evaluation and the
budget branches. A negative cached, evaluated or assumed result permits
only strong force. The positive-budget recursive branch
honors the per-hypothesis cap. Success and ordinary failure clear the
block only when this attempt installed it. Forced fallback writes into
the recursive cache and keeps its block bit. The cache separates EQUAL
and IFF and permits constant writes while blocked. Repeated hypotheses retain every trace position and can use
forces cached by an earlier failed candidate. The recursive calls use
source rewrite and backchain budgets, justified by a lexicographic
termination measure with a phase and structural size.
[Relief recurrence][relief] · [Cache lookup and update][cache] ·
[Ancestor check][ancestors] · [Heuristic term comparison][worse]

## Rule syntax restrictions

`quoteRange` wraps each matched term's source object in a quote and preserves
first-match map order. For each restriction, `extendGroundingSigma` prepends
a quoted variable name for every missing free occurrence, including
repetitions. Applied lambda bodies retain their own bindings. Each restriction
starts with the same quoted match. The evaluator visits restrictions in order
and stops at the first quoted NIL or ordinary evaluation failure.
[Quote range][quote-range] · [Variables][term-vars] · [Grounding and restriction order][syntax]

`Syntax.evaluate` uses the selected world's ordered definition spine and
`depth`. Zero depth fails before term dispatch. IF evaluates only its selected
arm at the current depth. Ordinary arguments evaluate in order at the current
depth, including the remaining arguments after an ordinary evaluation failure.
The syntax primitive arity table takes precedence over definitions. The first
named definition determines arity and body. Entering a definition or lambda
body consumes one level. Syntax evaluation does not consult `noexec`.
`LOGIC.CONSTANTP` recognizes the quoted term object and `LOGIC.TERM-<` counts
variables, calls and constant sizes before the shared Milawa object order.
[Syntax evaluator][syntax-eval] · [Definition lookup][definition-lookup] ·
[Term order][term-order] · [Primitive arithmetic][primitives]

Quoted NIL and evaluator failure remain distinct decisions. Both reject
only the current match, with its incoming cache and no new limited bit.
A reached 30-bit arithmetic hard error aborts the computation. A successful
restriction lets the rule proceed with the original matcher substitution.
`tryUnconditional_checked_record` and `trySigmas_checked_record` tie the
successful trial's exact trace encoding to the landed Level 8 compiler
and its checked Level 1 witness. The equivalence proof uses the rule
theorem and instantiated hypotheses.
[Unconditional rule trial][unconditional-trial] · [Conditional rule trial][trials]

## Live records and checked builders

- Level 9 computes forward traces for variables, quotes, IF, generic calls
  and applied lambdas. It uses ordered unconditional rule search, ground
  evaluation, congruence and beta. The builder guard compares the exact
  forward result and single forward child formula. `build_from_claims`
  rebrackets that checked proof for the reverse walk and transports
  each literal using its checked IFF trace. The compiler keeps using
  the supplied proof at obvious positions. [Source clause builder][urewrite-clause] · [Literal transport][update-clause]
- Level 10 computes the reverse CCStep record for quotes, variables,
  IF, NOT, lambdas and generic calls with both outside and inside rules. The sweep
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
  `build_from_live_claims` derives recipe sufficiency from the landed Level 8
  source context. It uses the landed CCStep witness theorem and identifies
  the same candidate returned by the local `build`. Both paths preserve
  the same child vector and conclusion.

[Unconditional core][urewrite] · [Conditional core][crewrite] ·
[Clause sweep][sweep] · [Fast projections][fast] · [Plan guard][plan]

## Ordered assumption database

`Assumptions.fromBox` inserts the reversed todo suffix followed by the
reversed done list, as in the two tail-first source folds. It stores the
original lists unchanged in the hypbox. Each update uses PRIMARY and
SECONDARY in the EQUAL table, their weakenings in the IFF table when
IFF tracking is enabled, then DIRECT-IFF and NEGATIVE-IFF. Per-table
insertion preserves first relevance and puts each changed row first.
[Assumption folds][assms] · [Table update][extend]

`Eqset.extend` preserves the source cons order when it adds a spoke or
changes a representative. `Eqset.join` constructs the bridge between
representatives using the exact TRANS1 and TRANS3 child order. The left
representative case reverses the left tail and transports the right tail.
The right representative case reverses the transported left tail. In
both arms the bridge is a child of the transported traces. After each
update the producer searches the EQUAL rows before the IFF rows, with
row and tail order preserved. `extend_preserves_contradiction` proves
that later successful updates retain the first contradiction.
[Eqset extension and joins][joins] · [Contradiction search][contradiction]

`Eqdatabase.tryEquiv` uses the selected relation table and takes the
first spoke with the requested RHS. `tryEquiv_rhs` proves the lookup
endpoint. `Assumptions.trace_spec` identifies the reversed rewrite
header and empty forced vector, and `trace_witness` constructs the
checked appeal using landed source facts. The lookup serves variable
rewrite, generic-call continuation and hypothesis relief. Free-variable
matching uses the ordered smart negations of the first EQUAL row
relevant to quoted NIL. The Level 10 sweep uses the computed contradiction
when present. The slow record retains every EqTrace node and child
position for both ASSUMPTIONS and contradiction, with a proved decode
round trip.
[Lookup][lookup] · [ASSUMPTIONS constructor][assumption-trace] · [Smart negation][smart-negate]

## IF and NOT dispatch

UREWRITE tests for zero budget before term dispatch. A three-argument IF
with positive budget rewrites its test in IFF mode. The reached arms use
the caller's mode and the same budget. A quoted test visits one arm with
the unchanged empty hypbox. When the test stays unquoted and both arms
produce the same term, `UREWRITE-IF-SPECIALCASE-SAME` has the original
test in its header and only the two arm traces as children. The general
case keeps test, yes, no in that order, even when the term is unchanged.
UREWRITE handles NOT as an ordinary named function.
[Unconditional dispatch][urewrite-if] · [Unconditional constructors][urewrite-if-builders]

CREWRITE uses the special dispatch for three-argument IF and unary NOT.
The other arities follow generic dispatch, with the live arity table
checked before clause computation. `crewrite_if_quoted` proves that a
known test passes its cache to the one selected arm and returns that
arm's cache and limited flag. For an unquoted rewritten test, the yes
arm prepends `NOT test-prime` and the no arm prepends `test-prime` to
independent copies of the parent assumption state. `assumeLeft_spec`
proves the box order and one extension of the existing database. Each
arm starts with a fresh empty cache. CREWRITE returns the condition
cache and discards both arm caches, keeping the source test/yes/no
trace order. The same-arm case ANDs the arm limited flags, the regular
general case ORs all three flags, and NEGATIVE-IF canonicalization
retains only the condition flag.
[Conditional dispatch][crewrite-if-not] · [Incremental assumption][assume-left] ·
[Conditional constructors][crewrite-if-builders]

Both rewriters append a NEGATIVE-IF trace to the general IF when the
rewritten arms are quoted NIL and T, in that order. CREWRITE's NOT
rewrites its argument in IFF mode at the caller's budgets, builds the
NOT trace in the caller's mode, and consults the unchanged assumption
state only if its output is nonquoted. An assumption extension to a
constant clears the limited flag. The argument cache is returned in
all NOT cases.
[NOT and NEGATIVE-IF constructors][not-builders]

The slow record stores the complete condition and arm order, the
unselected arm fields, branch-local hypboxes and the exact NOT extras.
`TraceRecord.decode_encode` covers every typed trace constructor. The
local checked proof paths reuse the landed IF and NOT builders. Fixtures
check a branch-dependent result, cache isolation and retention, ordered
assumption insertion, and exact rejection of switched arms or altered
NOT extras.

## Definition spine

`definitionSpine_iff` identifies exact equality of the ordered definition
lists, including shadowed definitions. `definitionsGuard_of_world`
transports the selected world's shape, arity and axiom-membership checks
to the Level 8 evaluator. Ground evaluation preserves `depth`, first
lookup and `noexec`. The live nonquoted evaluator requires this spine
correspondence, so a world with a different definition table cannot
silently use the ambient one. Ordinary GROUND in the live Levels 9–10
producers distinguishes an arithmetic hard error from a miss, so neither
producer can fall through to another rewrite after a reached overflow.
The landed Level 8 trace checker continues to use its existing logical
evaluator.
[Ground trace construction][ground] · [Generic evaluator][evaluator]

## Remaining source recurrences

- The typed projection computes the slow rule trial. The fast proof
  needs `RW.FAST-TRY-UREWRITE-RULE-LIST` to select the same first match and
  RHS, and `RW.FAST-CREWRITE-TRY-MATCHES` to preserve decision order,
  limited bits and the fast image of the cache on each trial. Lifting
  those results through the core and clause sweeps must prove the exact
  source residual, forced-formula order and plan failure decision.
  Raw ACL2 record decoding and objects outside the Milawa object domain
  remain outside the typed interface.
  [Fast unconditional trial][fast-trial] · [Fast match image][fast-match] ·
  [Fast clause sweep][fast]
- Each live evaluation uses
  the selected world's definition spine in both the evaluator and trace
  compiler. The mixed wrapper transports checked Level 1 witnesses back
  to the caller's original context.
- The wrapper supplies the caller tables and selected world's ordered
  definitions to the live claims guard. The envelope definitions serve
  inherited Level 8 GROUND. Level 10 callers with landed Level 8
  `SourceContext` can use `build_from_live_claims`. Level 11 can
  supply the forced formula derivations from its ordered clause bridge.
  The separate FAIL compiler forwards one checked proof of the original
  clause. The tactic-level constructor owns the progress test and the
  decision to emit FAIL.

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.World.Tests +Silmaril.Logic.Milawa.Level8.RuleTrace.IntegrationTests +Silmaril.Logic.Milawa.Level8.EqTrace.CcStepTests +Silmaril.Logic.Milawa.Level10.Typed.Tests +Silmaril.Logic.Milawa.Level10.Typed.ForcedTests +Silmaril.Logic.Milawa.Level10.Live.Tests +Silmaril.Logic.Milawa.Level10.Live.AssumptionsTests +Silmaril.Logic.Milawa.Level10.Live.IfNotTests +Silmaril.Logic.Milawa.Level10.Live.SyntaxTests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level10/Live/Tests.lean
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level10/Live/AssumptionsTests.lean
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level10/Live/IfNotTests.lean
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level10/Live/SyntaxTests.lean
```

| Source path under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `rewrite/crewrite.lisp` | `0fbcba7b2e7c2fe24c5653fb93b5cd64d57dea0444905d6181ae9e3edf87e512` |
| `rewrite/urewrite.lisp` | `33ec2f51fded67a3b253a0719de3082b7158443cfd65cd7d6507eb8174edb9b8` |
| `logic/quote-range.lisp` | `0d498e11968c1c60270f8b50fc626036923b13f1c066aa5abfaf607186ed2fa9` |
| `logic/term-order.lisp` | `6cd17ed33bc222a97aa4a1162cb2c4c7c807d3ac2f29c224672ebd23681fded8` |
| `rewrite/controlp.lisp` | `8450fc672a36da166f2161d448fa5ee321aeeab900fe85e1f2da3226d46bed2e` |
| `rewrite/syntax-evaluator.lisp` | `8cf3d95e6dfb37d62dc92705e491680e932ef2d9bd515a6e46c59cefd8233990` |
| `utilities/primitives.lisp` | `1426a36487cd759752a6dcb3bd75a8f960eba8c1f6d556ad9b5592917ffceb85` |
| `rewrite/match-free.lisp` | `fee226e909049779036e3448405549fa752c82d8e13b1acad408e484f31e453c` |
| `rewrite/ancestors.lisp` | `7a0ef2c336fb301e90bec3213eaa7da2ac3360c284c0ea2106e1060ac76c609b` |
| `rewrite/worse-termp.lisp` | `973bd39c9e6dc86f67207d0f56654c51ce24d7c4838b837a9569b3682b22b082` |
| `rewrite/assms/assmsp.lisp` | `d834233c082cb974ae9cd3aa040c14f1e01176b9a9087df37b4ac912890c2f5a` |
| `rewrite/assms/add-equality.lisp` | `5c8438ddef7c1df5ad5f0a9fa4e671f606a107b62df0e2483f9b44486ea7111a` |
| `rewrite/assms/eqdatabasep.lisp` | `677ba76981a75ba84927258a92120eb17d2e332efc33a2d6b9ce863a14aeba72` |
| `rewrite/assms/try-equiv-database.lisp` | `7e6ef33098569439d8bf7c951d9fd7638c5078f23956686f36599ad9c0418792` |
| `rewrite/assms/transitivity-eqtraces.lisp` | `cf4fc781d9628b8a1d3db29b2b0fc430fe27b61d4e48c3b77aa1b62f21d87a6d` |
| `clauses/smart-negate.lisp` | `af520a5ea0e681eb8062f8fc992a2b5f69e044d25dd4a57c1750746d988c41a8` |

[theory]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/theoryp.lisp#L594-L617
[patmatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/patmatch-term.lisp#L40-L111
[match-free]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/match-free.lisp#L198-L422
[trials]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L493-L558
[syntax]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/controlp.lisp#L227-L323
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
[joins]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/add-equality.lisp#L332-L414
[contradiction]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqdatabasep.lisp#L361-L367
[lookup]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/try-equiv-database.lisp#L270-L321
[assumption-trace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-builders.lisp#L397-L410
[smart-negate]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/smart-negate.lisp#L40-L68
[urewrite-if]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite.lisp#L46-L91
[crewrite-if-not]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/crewrite.lisp#L268-L338
[assume-left]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/assmsp.lisp#L507-L531
[urewrite-if-builders]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/urewrite-builders.lisp#L47-L204
[crewrite-if-builders]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-builders.lisp#L46-L252
[not-builders]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-builders.lisp#L963-L1100
[syntax-eval]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/syntax-evaluator.lisp#L47-L300
[urewrite-clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/urewrite-clause.lisp#L45-L65
[update-clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/update-clause-iff-bldr.lisp#L104-L320
[quote-range]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/quote-range.lisp#L41-L48
[term-vars]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L218-L255
[definition-lookup]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/definitions.lisp#L122-L129
[term-order]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/term-order.lisp#L599-L739
[primitives]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/primitives.lisp#L152-L227
[unconditional-trial]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/urewrite-builders.lisp#L313-L340
[fast-trial]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-traces.lisp#L977-L1034
[fast-match]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/fast-crewrite.lisp#L1081-L1170
