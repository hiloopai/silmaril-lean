# Milawa Level 8 trace and CCStep witnesses

This port uses the `Term`, `Formula`, `Context`, `Level.Refines` and
`Level1.Derives` API from [#7005](https://github.com/hiloopai/silmaril-lean/pull/7005).
Its two local rule entry points are `RW.CCSTEP-LIST-BLDR` and
`RW.COMPILE-TRACE`. They use actual Milawa formulas. A literal is
`PNOT*(PEQUAL*(term, (QUOTE NIL)))`. A nonempty clause is that literal
sequence folded into the right-associated Level 1 disjunction. [Term formula][term] ·
[Clause formula][clause] · [Upstream notice](../../../NOTICES/milawa/LICENSE.md)

The consolidation starts at [#7023 at `886b87ff4b`][ordered-base] and
combines [argument congruence][congruence-pr], [ordered EqTrace][eqtrace-pr]
and [GROUND][ground-pr]. It also incorporates the [rule trace
compilers][rule-pr], the four rewrite-driven IF builders and
[nonquoted obvious CCStep sufficiency][obvious-pr]. The typed coverage
table follows the ACL2 8.7 dispatcher. [Pinned dispatch][traceenv]

## Checker and builder contracts

The upstream pin is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The local checker reads a typed
rule appeal with Level 1 proof children. It first requires each child to
pass Level 1 in the supplied context. The source-field guard checks the
method, payload, terms and arities, result formula, and exact ordered
child conclusions. A successful reduction constructs a Level 1 appeal
with the same conclusion, then checks the whole candidate in the same
context. `ruleLevel_refines` gives that executable reduction,
`ruleLevel_contract` gives `Level1.Derives`, and the API's
`Level.Contract.sound` gives semantic soundness under its usual
interpretation hypotheses. Those hypotheses play no part in acceptance.
[Level 8 step dispatcher][dispatcher] · [CCStep recognizer][cccheck] ·
[Trace recognizer][tracecheck]

| Branch | Supported typed source fields | Level 1 construction |
| --- | --- | --- |
| Ordinary CCStep | An IFF trace whose hypbox and LHS match the CCStep, with a non-obvious RHS. The first child's conclusion has the exact result formula. | For all four left/right layouts, place the rewritten literal under the exact common disjunct. Use the pinned IFF substitution recipe, then restore the original grouping. |
| Obvious CCStep | A matching IFF trace whose RHS is a non-NIL quoted object or one of the four negative encodings with NIL guts. | Prove the obvious literal using checked source facts and primitive evaluation as needed. Apply the same IFF substitution and restore the original grouping. |
| Contradiction CCStep | An ordered typed EqTrace accepted in the exact hypbox, with one of the four contradiction endpoint tests below. | Refute the compiled relation to prove the hypbox, then expand by the original literal and restore left/right grouping. |
| Trace compiler | The nineteen typed trace methods below, including nested children in source order. The same compiler serves both Level 8 entry points. | `Trace.compile_accepted` proves acceptance of the exact appeal returned by `Trace.compile` from the recursive field guard, checked forced proofs, and explicit arities and context facts. `compile_trace_lower` relates that proof to the standalone rule's ordered children and result. |

Source CCStep lists start at the terminal step and unwind toward the
original goal. The head may be closed. Every subsequent step requires
the preceding exact original goal as its residual. The checker requires a
residual child first when the header step is open, then the
last-occurrence deduplication of all forced formulas. Trace nodes use the
pinned recursive `FAST-MERGE` order. When both child lists are nonempty it
reverses the left list's tail before its head and the right list.
CCStep lists then append each step's forced list in terminal-first order. The
builder searches only the forced segment and uses the first proof of the
exact formula. The typed guard lemmas state
these exact field constraints, including context arities and trace shape.
`accepts_iff` separately characterizes success using the checked children
and the generated Level 1 witness. [Low CCStep builders][ccbuilder] ·
[FAIL and beta guards][leaf] · [FORCE guard][force] ·
[Negative IFF guard][negiff] · [Contradiction kind][contradiction] · [Term order][order] · [Source merge][forced] · [Forced collection][forced-recursion] ·
[CCStep collection][forced-cc]

### CCStep adapter for plan compilers

Call `compileCcsteps ctx first rest children` with a nonempty
terminal-first list and the checked appeals for
`(ccstepPremises first rest).ordered`. Use `ccstepsAppeal` to obtain
the corresponding typed source guard. The optional residual proof
occupies the first slot for an open head. A closed head has no residual
slot. `RulePremises.split` separates those roles before lookup, so
equal claims can occupy both roles. `RulePremises.split_claims` proves
that each resulting segment has exactly the specified conclusions.
Trace compilation resolves each force occurrence against the forced
segment, choosing its first matching proof. [Source premises][cccheck] ·
[Force lookup][force-build]

`compileCcsteps_spec` certifies a returned appeal at
`(rest.getLast?.getD first).originalGoal` in the caller's context,
with the exact ordered child conclusions. For open rewrite heads
and heads closed by a quoted or nonquoted obvious RHS,
`compileCcsteps_of_guard` proves that the executable adapter succeeds
from the source guard, checked children, `TraceArities` and
`CcStep.rewriteFacts` for every step. This covers all four ordinary
residual hypbox layouts. The chain proof passes each checked original
goal to the next open step at its exact residual formula and shares
the forced segment across every step. The context facts are the
recursive trace facts, the four literal-substitution theorem
memberships below, and the selected obvious-literal facts when the
head closes. `compileCcsteps_of_contradiction_head` proves success when
any of the four EqTrace contradiction arms closes the head and each
compatible rewrite tail step supplies its recursive facts. The head
contributes neither a residual slot nor a forced formula.
[Goal formulas][ccstep-goals] · [Open recipe][ccstep-usual] ·
[Closed recipe][ccstep-proved] · [Source list compatibility][ccstep-compatible] ·
[Nonquoted recipes and audit](milawa-level8-obvious-ccstep.md)

## Predecessor interface

The new path composes with #7005 today. It constructs Level 1
`PROPOSITIONAL-SCHEMA`, `EXPANSION`, `ASSOCIATIVITY`, `CUT`,
`CONTRACTION`, `AXIOM`, `THEOREM`, `INSTANTIATION`,
`FUNCTIONAL-EQUALITY`, `BETA-REDUCTION` and `BASE-EVAL` appeals. It needs the following exact
formula memberships only when their recipes are used. Membership is
checked by the existing Level 1 rules. [Source IFF recipes][iff] ·
[Source PEQUAL recipes][pequal] · [Source obvious-term builder][obvious]

| Use | Exact source facts |
| --- | --- |
| Ordinary and obvious IFF substitution | Theorem formulas `THEOREM-IFF-T-WHEN-NOT-NIL`, `THEOREM-TRANSITIVITY-OF-IFF`, `THEOREM-NOT-T-OR-NOT-NIL`, and `THEOREM-IFF-T-WHEN-NIL` |
| Obvious IFF of NIL with NIL | Theorem formula `THEOREM-REFLEXIVITY-OF-IFF`, then `THEOREM-NOT-T-OR-NOT-NIL` to obtain the literal |
| Obvious quoted objects | `AXIOM-T-NOT-NIL` for T. Otherwise `AXIOM-EQUAL-WHEN-SAME`, `THEOREM-NOT-T-OR-NOT-NIL` and EQUAL base evaluation. |
| Obvious `NOT NIL` | `DEFINITION-OF-NOT`, IF base evaluation, `THEOREM-TRANSITIVITY-OF-PEQUAL`, and `THEOREM-NOT-T-OR-NOT-NIL` |
| Obvious `IF NIL NIL T` and `EQUAL NIL NIL` | IF or EQUAL base evaluation and `THEOREM-NOT-T-OR-NOT-NIL` |

The typed EqTrace compiler supplies `RW.EQTRACE-BLDR` relations and
`RW.EQTRACE-CONTRADICTION-BLDR` refutations under the exact ordered
hypbox. GROUND supplies definition-backed evaluation in the same live
context as the surrounding trace. The rewrite-driven IF builders reuse
the checked Level 2 propositional reshaping recipes. The cumulative
dispatcher delegates inherited nodes to the concrete Level 7 step and
checks their children at active Level 8.
[Mixed recursion](milawa-level8-mixed-checker.md)
[EqTrace contracts](milawa-level8-eqtrace.md) ·
[GROUND contracts](milawa-level8-ground.md) · [Level 8 dispatcher][dispatcher]

## Typed trace methods

The following are selected recipe requirements. The executable field
guard checks source shape, terms, hypboxes, endpoints, modes and recursive
arity checks. `Trace.contextFacts` states exact formula memberships and
`TraceArities` supplies the four fixed source arities. The witness
theorems use these premises and actual Level 1 checks for the input
proofs to derive acceptance of their output appeals. The local checker
also checks its constructed appeal at runtime. [Recursive builder
contract][trace-builder]

| Method | Typed source shape and selected builder context |
| --- | --- |
| `FAIL` | Nil extras and no children. Endpoints agree. Use the matching `THEOREM-REFLEXIVITY-OF-IFF` or `THEOREM-REFLEXIVITY-OF-EQUAL`. [Recognizer][leaf] · [Compiler][fail-build] · [EQUAL reflexivity][equal-refl] |
| `BETA-REDUCTION` | Nil extras and no children. Applied lambda and exact simultaneous substitution. Level 1 beta, then `THEOREM-IFF-FROM-PEQUAL` in IFF mode or `AXIOM-EQUAL-WHEN-SAME` in EQUAL mode. [Recognizer][leaf] · [Compiler][beta-build] |
| `FORCE` | Nil extras and no children. IFF mode, quoted T RHS. Use an already checked proof of the exact trace formula, including its hypbox. [Recognizer][force] · [Compiler][force-build] |
| `TRANSITIVITY` | Nil extras and two ordered children. Both share the parent hypbox/mode and their endpoints join exactly. Use the matching `THEOREM-TRANSITIVITY-OF-IFF` or `THEOREM-TRANSITIVITY-OF-EQUAL`. [Recognizer][trans-guard] · [Compiler][trans-build] · [EQUAL theorem][equal-trans] |
| `WEAKENING` | Nil extras and one child with an empty hypbox and the same endpoints/mode. Expand by the target hypbox when nonempty. [Recognizer][weaken-guard] · [Compiler][weaken-build] |
| `IF-SPECIALCASE-NIL` | Nil extras. Condition child in IFF mode with quoted NIL RHS, followed by the else-arm child in output mode. Both share the parent hypbox. Use the selected `RW.THEOREM-IFF-IMPLIES-{EQUAL,IFF}-IF-SPECIALCASE-NIL`. [Recognizer][basic-if] · [Compiler][if-build] · [Clauses][if-clauses] |
| `IF-SPECIALCASE-T` | Nil extras. Condition child in IFF mode with any quoted non-NIL RHS, followed by the then-arm child in output mode. Both share the parent hypbox. Use the selected `RW.THEOREM-IFF-IMPLIES-{EQUAL,IFF}-IF-SPECIALCASE-T`. The quoted inequality uses EQUAL base evaluation, `AXIOM-EQUAL-WHEN-SAME`, and `THEOREM-NOT-T-OR-NOT-NIL`. [Recognizer][basic-if] · [Compiler][if-build] · [Clauses][if-clauses] · [Constant inequality][quote-nonnil] |
| `NOT` | One IFF child in the same hypbox, with LHS equal to the NOT argument. Quoted T maps to NIL, quoted NIL to T, every other RHS to its NOT application. Source ignores extras. Use `RW.COMPILE-NOT-LEMMA1` and the output-mode conversion. The T arm also uses `THEOREM-NOT-WHEN-NOT-NIL` and `AXIOM-T-NOT-NIL`. The NIL arm uses `THEOREM-NOT-WHEN-NIL` and `AXIOM-REFLEXIVITY`. Both constant arms use `THEOREM-TRANSITIVITY-OF-PEQUAL`. [Recognizer][basic-if] · [Compiler and clauses][not-build] |
| `NEGATIVE-IF` | Nil extras and no children. `(IF x NIL T) → (NOT x)` in either output mode. Use `DEFINITION-OF-NOT`, `THEOREM-COMMUTATIVITY-OF-PEQUAL` and the output-mode conversion. [Recognizer][basic-if] · [Compiler][negative-if-build] · [PEQUAL commutation][pequal-commute] |
| `EQUIV-BY-ARGS` | NIL extras. Same named function and exact ordered arguments from EQUAL children in the identical hypbox. The local recipe uses Level 1 functional equality and converts the result to EQUAL or IFF. [Recognizers][congruence] · [Guard and recipe](milawa-level8-congruence.md) |
| `LAMBDA-EQUIV-BY-ARGS` | NIL extras. Identical formals and body, with ordered EQUAL children for the actuals in the identical hypbox. The local recipe uses dual substitution and Level 1 beta reduction before the EQUAL or IFF conversion. [Recognizers][congruence] · [Guard and recipe](milawa-level8-congruence.md) |
| `ASSUMPTIONS` | EqTrace extras and no trace children. Validate the recursively ordered EqTrace with matching mode, reversed endpoints, and the parent's exact hypbox. Compile and reverse the relation in that hypbox. The forced list is empty. [Recognizer][assumptions] · [EqTrace integration](milawa-level8-eqtrace.md#typed-dispatcher-integration) |
| `GROUND` | Natural depth extras and no children. Check groundness, arities, and the exact canonical RHS using the live definitions and axioms. The selected recipe proves the EQUAL or IFF result under the same hypbox. The forced list is empty. [Recognizer][ground] · [Evaluator and witness](milawa-level8-ground.md) |
| `UREWRITE-RULE` | Rule and substitution extras, empty rule hypotheses and no children. Check exact first-match pattern instantiation, rule arities, and membership of the rule clause in the live theorem table. [Recognizer][urewrite-guards] · [Rule compiler](milawa-level8-rule-trace.md) |
| `CREWRITE-RULE` | The same rule/environment checks and one ordered IFF-to-T child per instantiated hypothesis, including repeated hypotheses, under the exact parent hypbox. The compiler discharges each instantiated hypothesis in that order. [Recognizer][crewrite-guards] · [Rule compiler](milawa-level8-rule-trace.md) |
| `UREWRITE-IF-SPECIALCASE-SAME` | NIL extras and an empty hypbox on the parent and both ordered arm children. Both arms produce the exact parent RHS in its mode. The builder takes the test from the LHS and uses IFF reflexivity. [Recognizer][urewrite-if] · [Compiler][urewrite-if-builder] |
| `UREWRITE-IF-GENERALCASE` | NIL extras and an empty hypbox on the parent and all three children. The IFF test child comes first and the ordered arm children use the parent mode. Their endpoints give both IF terms. [Recognizer][urewrite-if] · [Compiler][urewrite-if-builder] |
| `CREWRITE-IF-SPECIALCASE-SAME` | NIL extras. The IFF test child shares the exact parent hypbox. The then/else children prepend `(NOT testRhs)` / `testRhs` to the left list and preserve the right list. Both arms produce the exact parent RHS in its mode. [Recognizer][crewrite-if] · [Compiler][crewrite-if-same-builder] |
| `CREWRITE-IF-GENERALCASE` | NIL extras and the same ordered test and arm hypbox checks as the conditional same-arm tag. The child endpoints give both IF terms. [Recognizer][crewrite-if] · [Compiler][crewrite-if-general-builder] |

The source builders select ordinary or common-disjunct variants from
the hypbox. The Lean constructions pass that common disjunct directly
to the shared inference functions. The selected recipe facts above can
be smaller than the upstream `DEFOBLIGATIONS` closure. For example, the
declared NOT obligations include both constant cases and both output
conversions even for a trace using just one branch. For `TRANSITIVITY`
the source's obligation list names
`BUILD.DISJOINED-TRANSITIVITY-OF-PEQUAL` alongside the plain IFF and
EQUAL builders and the disjoined IFF builder. Its executable EQUAL arm
uses `BUILD.DISJOINED-TRANSITIVITY-OF-EQUAL`. The local proof uses the
exact selected theorem in each mode. [TRANSITIVITY source][trans-build]

### Congruence and remaining builder interfaces

A trace constructor needs the actual parent and ordered child
`TraceHeader` values. `TraceHeader.formula` gives the exact relation
under its hypbox. Its builder proof takes checked Level 1 child appeals
of those formulas in the same `Context`, the typed matcher result and
the required context facts. The recursive compiler can add new
constructors by providing those data to their builders after the
recursive child calls.

`Trace.congruence_guard_iff` combines the local typed matcher with each
child's recursive guard. `Trace.compileList` retains argument order when
feeding the child's Level 1 appeal to the local witness. The separate
`Trace.forcedList` uses the source right-recursive `FAST-MERGE`.
`compile_trace_guard_iff` requires the exact last-occurrence-deduplicated
list of forced formulas. `Trace.compile_accepted` covers both tags with
the local recipe facts and each child's recursive facts.
[Forced collection][forced-recursion]

`Trace.ground_guard` identifies the recursive guard with the standalone
GROUND guard, and `Trace.ground_forced` fixes its empty contribution.
`Trace.compile ctx forced` passes the same live `Context` throughout the
recursive compiler and the CCStep fold. Its GROUND arm uses
`Ground.reduce`. The soundness proof uses `Ground.reduce_accepted` with
`Ground.ProofFacts ctx`. Both local rule entry points use this arm.
[GROUND evaluator and proof facts](milawa-level8-ground.md)

`Level8.Inference.Thms` exposes checked axiom and theorem instantiation,
hypbox expansion, common-disjunct resolution, PEQUAL-to-IFF/EQUAL
conversion, PEQUAL transitivity under an optional common disjunct, and
PEQUAL commutation without a disjunct. The EqTrace and contradiction
recipes build the exact checked disjunction or original goal from those
typed inputs. [EqTrace entry points](milawa-level8-eqtrace.md) ·
[Upstream contradiction builder][eqbuild]

The rule tags share `RuleTrace.Fields.Defs` over the landed World types.
`Trace.conditionalRule_guard_iff` relates the recursive guard to the
exact local rule fields and every child guard. The compiler uses
`Trace.compileList` to pass all hypothesis occurrences to the builder.
`Trace.conditionalRule_forced` gives the pinned right-recursive
`FAST-MERGE` of their forced formulas. Only the final premise vector uses
last-occurrence deduplication. For the unconditional rule, the forced
list is empty. [Rule guards and proofs](milawa-level8-rule-trace.md) ·
[Source forced collection][forced-recursion]

Both IF modes of the two same-arm tags use
`RW.THEOREM-{EQUAL,IFF}-OF-IF-X-Y-Y`. Both modes of the general tags
use `RW.THEOREM-IFF-IMPLIES-{EQUAL,IFF}-IF-COMBINED`. For unconditional
arms the builder adds the conditional literals by expansion. For
conditional arms it uses the existing Level 2 reductions for
`RW.CREWRITE-TWIDDLE-BLDR` and `RW.CREWRITE-TWIDDLE2-BLDR` with one
or two nonempty parent lists. An empty parent requires no reshaping.
`RewriteIf.Step.compile_accepted` proves the exact Level 1 witness
from the typed guard, selected theorem memberships and checked
children. `Trace.compile_accepted` applies it in either entry point.
[Source clauses][if-combined] · [Hypbox reshaping][if-twiddle]

### Public source wrapper

`LEVEL8.PROOFP` requires the exact outer tag, no ordinary children,
and the two-element extras tuple `(defs core)`. The wrapper requires
`MAPP ATBL` and lookup arities NOT/1, EQUAL/2, IFF/2 and IF/3. It
checks `DEFINITION-LISTP DEFS`, definition formula arities and
`DEFS ⊆ AXIOMS`. It recognizes the core as an appeal, checks exact
outer/core conclusion equality and runs the cumulative Level 8 auxiliary
checker with those definitions, axioms, theorems and arities.
`@obligations level8.step-okp` expands through `RW.COMPILE-TRACE`,
`RW.CCSTEP-LIST-BLDR` and `LEVEL7.STEP-OKP`. It applies globally,
including builder branches unused by the core. The source recursive
trace and CCStep proof contracts also require checked input proofs,
definition-list validity, definition arities and axiom inclusion,
forced-formula coverage, the four fixed arities and their respective
expanded builder obligations. CCSteps additionally require admissible
EqTrace data, arities for the terms and hypboxes, and the exact checked
residual when the first step is open. The trace environment dispatcher
adds per-node checks for `UREWRITE-RULE` and `CREWRITE-RULE`, which
the typed guards check in the live context. The other seventeen tags
take its default success arm. [Wrapper][wrapper] ·
[Dispatcher][dispatcher] · [Trace proof contract][trace-builder] ·
[CCStep proof contract][ccstep-contract] · [Trace environment][traceenv]

## Typed coverage and boundaries

All 19 pinned `RW.TRACE-STEP-OKP` tags in the coverage table have
recursive typed guards and same-context Level 1 witness proofs.
[Pinned dispatch][traceenv]

The independent eight-tag EqTrace dispatcher covers `PRIMARY`,
`SECONDARY`, `DIRECT-IFF`, `NEGATIVE-IFF`, `TRANS1`, `TRANS2`,
`TRANS3` and `WEAKENING` on typed inputs. The ordered CCStep adapter
proves sufficiency for open heads, quoted obvious heads, the four
nonquoted heads `(NOT NIL)`, `(IF NIL NIL T)`, `(EQUAL NIL NIL)` and
`(IFF NIL NIL)`, and all four contradiction arms. These results require
the selected context facts and compatible rewrite tails.
[EqTrace contracts](milawa-level8-eqtrace.md) ·
[Nonquoted head contract](milawa-level8-obvious-ccstep.md)

The cumulative typed checker uses the exact outer `LEVEL8.PROOFP`
envelope and the landed Levels 1–7 dispatcher. Its local guards use
the ordered premise contracts above. `Mixed.check_witness` supplies a
checked Level 1 appeal in the input context, including for mixed trees.
[Source dispatcher][dispatcher] · [Wrapper and witness](milawa-level8-mixed-checker.md)

## Raw codec obligations

The branch starts after projection to Lean `Term`, `Formula`,
`Hypbox`, `Trace`, `EqTrace.Tree`, and `RuleAppeal`. Source correspondence
requires decoding or relationally specifying the actual objects and
proving that the source recognizers, arity collection, lookups, method
projections, formulas, and ordered premises agree with those typed
operations on the covered cases. The outstanding encodings are:

- Source symbol identity, NIL/T booleans and quote, call, lambda, formula,
  arity-table, definition-list, and appeal representations. Check exact
  wrapper tuple lengths and any recognizer-specific proper-list tests.
- A rewrite trace is
  `((method . rhs) (lhs . iffp) hypbox extras . subtraces)`.
  A hypbox is `(left . right)` with two proper term lists. Preserve
  source `car` and `cdr` projections and per-method child/extra tests.
  The generic fast trace-list recognizer stops at an atom and some
  method recognizers count cons cells with `LEN`. A general requirement
  that every subtrace tail be NIL would require a correspondence
  argument. In particular, the methods using `(not subtraces)`
  explicitly require NIL, while NOT never tests the extras slot.
  [Trace layout][trace-layout] · [Fast recognizer][fast-trace] ·
  [Hypbox layout][hypbox-layout] · [Method guards][basic-if]
- A CCStep is `((term . hypbox) . (contradiction? . trace?))` with
  the exclusive evidence branches checked by the source. An EqTrace
  is `((lhs . rhs) iffp method . subtraces)`; its admissibility also
  requires strict source term order. The raw bridge must establish
  field and arity alignment, the exact original and residual formulas
  and recursive `FAST-MERGE`, append and last-occurrence deduplication
  of forced goals. [CCStep layout][ccstep-layout] · [EqTrace layout][eqtrace-layout] ·
  [Forced collection][forced-recursion]

Source-positive completeness for raw ACL2 inputs requires a decoder and
correspondence with the source recognizers, expanded obligations, and
inherited typed coverage. The theorems here establish same-context
derivability and validity for the accepted typed appeals.

## Verification

Run the warnings-strict combined build on the Level 8 and inherited fixtures.

```sh
lake --no-ansi --fail-fast build --wfail \
  +Silmaril.Logic.Milawa.Level1.Tests \
  +Silmaril.Logic.Milawa.Level2.Tests \
  +Silmaril.Logic.Milawa.World.Tests \
  +Silmaril.Logic.Milawa.ClauseRules.Level7.MixedTests \
  +Silmaril.Logic.Milawa.Level8.Wrapper.Tests \
  +Silmaril.Logic.Milawa.Level8.Mixed.Tests \
  +Silmaril.Logic.Milawa.Level8.Tests \
  +Silmaril.Logic.Milawa.Level8.Congruence.Tests \
  +Silmaril.Logic.Milawa.Level8.EqTrace.Tests \
  +Silmaril.Logic.Milawa.Level8.EqTrace.AssumptionsTests \
  +Silmaril.Logic.Milawa.Level8.EqTrace.CcStepTests \
  +Silmaril.Logic.Milawa.Level8.Ground.Tests \
  +Silmaril.Logic.Milawa.Level8.Ground.IntegrationTests \
  +Silmaril.Logic.Milawa.Level8.RuleTrace.Tests \
  +Silmaril.Logic.Milawa.Level8.RuleTrace.Conditional.Tests \
  +Silmaril.Logic.Milawa.Level8.RuleTrace.IntegrationTests \
  +Silmaril.Logic.Milawa.Level8.RewriteIf.Tests \
  +Silmaril.Logic.Milawa.Level8.ObviousTerm.Tests
```

Each fixture also runs with `lake env lean --trust=0 -DautoImplicit=false
-DwarningAsError=true` for the axiom audit. The rule fixture checks
hypotheses `X, Y, X` in separate positions with forced goals deduplicated
after source merging. The rewrite-driven IF fixtures check both output
modes, all four parent hypbox layouts for conditional traces, and ordered
forcing through both entry points. The CCStep fixtures exercise the
ordered residual split, the quoted and nonquoted closed heads, and all
four contradiction-headed chains.

[ordered-base]: https://github.com/hiloopai/silmaril-lean/commit/886b87ff4b300493dac6d5673d23facf9e745bae
[congruence-pr]: https://github.com/hiloopai/silmaril-lean/pull/7057
[eqtrace-pr]: https://github.com/hiloopai/silmaril-lean/pull/7070
[ground-pr]: https://github.com/hiloopai/silmaril-lean/pull/7066
[rule-pr]: https://github.com/hiloopai/silmaril-lean/pull/7068
[obvious-pr]: https://github.com/hiloopai/silmaril-lean/pull/7084

[term]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/term-formula.lisp#L44-L47
[clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp#L51-L59
[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L42-L62
[cccheck]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccstep-check.lisp#L79-L106
[tracecheck]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-compiler.lisp#L335-L355
[ccbuilder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L710-L904
[leaf]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-recognizers.lisp#L44-L180
[force]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-recognizers.lisp#L259-L276
[negiff]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/negative-iff-eqtrace.lisp#L42-L60
[contradiction]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/contradictionp.lisp#L42-L69
[iff]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/iff.lisp#L229-L293
[pequal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L191-L306
[obvious]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/clean-clauses.lisp#L497-L549
[eqtrace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtrace-okp.lisp#L47-L90
[eqbuild]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/contradiction-bldr.lisp#L212-L255
[traceenv]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-okp.lisp#L43-L81
[subst]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic-bldrs.lisp#L43-L66
[order]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/term-order.lisp#L718-L741
[trans-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-recognizers.lisp#L66-L91
[trans-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-compilers.lisp#L159-L187
[equal-trans]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp#L234-L258
[weaken-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-recognizers.lisp#L283-L302
[weaken-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-compilers.lisp#L538-L550
[urewrite-guards]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/urewrite-recognizers.lisp#L130-L176
[crewrite-guards]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-recognizers.lisp#L163-L224
[congruence]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-recognizers.lisp#L100-L157
[basic-if]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-recognizers.lisp#L220-L365
[urewrite-if]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/urewrite-recognizers.lisp#L45-L122
[crewrite-if]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-recognizers.lisp#L45-L153
[ground]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-recognizers.lisp#L190-L213
[assumptions]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-recognizers.lisp#L228-L250
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L254-L288
[forced]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/collect-forced-goals.lisp#L98-L114
[forced-cc]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L575-L617
[trace-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-compiler.lisp#L291-L323
[ccstep-contract]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L1226-L1254
[fail-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-compilers.lisp#L110-L126
[equal-refl]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp#L46-L59
[beta-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-compilers.lisp#L482-L504
[if-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-compilers.lisp#L643-L752
[if-clauses]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-if-lemmas.lisp#L42-L162
[quote-nonnil]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp#L328-L339
[not-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/not-compiler.lisp#L115-L274
[negative-if-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/not-compiler.lisp#L43-L69
[pequal-commute]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L57-L75
[trace-layout]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/tracep.lisp#L100-L131
[fast-trace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/tracep.lisp#L785-L828
[hypbox-layout]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/hypboxp.lisp#L42-L63
[ccstep-layout]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L112-L151
[eqtrace-layout]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/assms/eqtracep.lisp#L51-L74
[force-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-compilers.lisp#L493-L510
[forced-recursion]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/collect-forced-goals.lisp#L243-L274
[ccstep-goals]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L440-L490
[ccstep-usual]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L866-L907
[ccstep-proved]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L754-L806
[ccstep-compatible]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L1024-L1033
[urewrite-if-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/urewrite-compilers.lisp#L44-L136
[crewrite-if-same-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-compilers.lisp#L46-L126
[crewrite-if-general-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-compilers.lisp#L332-L379
[if-combined]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/if-lemmas.lisp#L114-L631
[if-twiddle]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/prop.lisp#L40-L73
