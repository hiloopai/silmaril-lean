# Milawa Level 8 trace and CCStep witnesses

This port uses the `Term`, `Formula`, `Context`, `Level.Refines` and
`Level1.Derives` API from [#7005](https://github.com/hiloopai/silmaril-lean/pull/7005).
Its two local rule entry points are `RW.CCSTEP-LIST-BLDR` and
`RW.COMPILE-TRACE`. They use actual Milawa formulas. A literal is
`PNOT*(PEQUAL*(term, (QUOTE NIL)))`. A nonempty clause is that literal
sequence folded into the right-associated Level 1 disjunction. [Term formula][term] ·
[Clause formula][clause] · [Upstream notice](../../NOTICES/milawa/LICENSE.md)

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
| Contradiction CCStep | A leaf `NEGATIVE-IFF` eqtrace from quoted NIL to quoted T, with Boolean IFF mode and a negative hypothesis whose guts are NIL. | Prove the indicated obvious hypothesis and inject it into the actual left or right hypothesis clause. Expand and associate to the original goal. |
| Trace compiler | The eleven typed trace methods below, including nested children in source order. The same compiler serves both Level 8 entry points. | `Trace.compile_accepted` proves acceptance of the exact appeal returned by `Trace.compile` from the recursive field guard, checked forced proofs, and explicit arities and context facts. `compile_trace_lower` relates that proof to the standalone rule's ordered children and result. |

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
and heads closed by a quoted non-NIL RHS,
`compileCcsteps_of_guard` proves that the executable adapter succeeds
from the source guard, checked children, `TraceArities` and
`CcStep.rewriteFacts` for every step. This covers all four ordinary
residual hypbox layouts. The chain proof passes each checked original
goal to the next open step at its exact residual formula and shares
the forced segment across every step. The context facts are the
recursive trace facts, the four literal-substitution theorem
memberships below, and the selected quoted-literal facts when the
head closes. [Goal formulas][ccstep-goals] · [Open recipe][ccstep-usual] ·
[Closed recipe][ccstep-proved] · [Source list compatibility][ccstep-compatible]

## Predecessor interface

The new path composes with #7005 today. It constructs Level 1
`PROPOSITIONAL-SCHEMA`, `EXPANSION`, `ASSOCIATIVITY`, `CUT`,
`CONTRACTION`, `AXIOM`, `THEOREM`, `INSTANTIATION`,
`BETA-REDUCTION` and `BASE-EVAL` appeals. It needs the following exact
formula memberships only when their recipes are used. Membership is
checked by the existing Level 1 rules. [Source IFF recipes][iff] ·
[Source PEQUAL recipes][pequal] · [Source obvious-term builder][obvious]

| Use | Exact source facts |
| --- | --- |
| Ordinary and obvious IFF substitution | Theorem formulas `THEOREM-IFF-T-WHEN-NOT-NIL`, `THEOREM-TRANSITIVITY-OF-IFF`, `THEOREM-NOT-T-OR-NOT-NIL`, and `THEOREM-IFF-T-WHEN-NIL` |
| Obvious IFF of NIL with NIL | Theorem formula `THEOREM-REFLEXIVITY-OF-IFF`, then `THEOREM-NOT-T-OR-NOT-NIL` to obtain the literal |
| Obvious quoted objects | `AXIOM-T-NOT-NIL` for T. Otherwise `AXIOM-EQUAL-WHEN-SAME`, `THEOREM-NOT-T-OR-NOT-NIL` and EQUAL base evaluation. |
| Obvious `NOT NIL` | Axiom formula `DEFINITION-OF-NOT` and theorem formula `THEOREM-TRANSITIVITY-OF-PEQUAL` |

The next predecessor interface needed for **general** CCStep
contradictions is `RW.EQTRACE-BLDR` and `RW.EQTRACE-CONTRADICTION-BLDR`
with the actual hypbox and ordered endpoints, plus their exact-context
reductions to Level 1. The remaining eqtrace methods are `PRIMARY`,
`SECONDARY`, `TRANS1`, `TRANS2`, `TRANS3`, `WEAKENING`, and
`DIRECT-IFF`, and the remaining `NEGATIVE-IFF` leaves also need coverage.
The proof of a complementary-term contradiction uses
`CLAUSE.STANDARDIZE-NEGATIVE-TERM-BLDR`. The supported NIL/T leaf here
can already obtain an exact proof from its obvious hypothesis.
[Eqtrace checker][eqtrace] · [Contradiction builder][eqbuild]

For the remaining ordinary traces, the main interfaces are the Level 4
`RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA1` and `LEMMA2` rule-instantiation
paths, rewrite-driven IF builders, and the definition-backed ground evaluator.
Each needs exact typed inputs and a checked same-context Level 1 result.
`CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR` and its disjoined form already
lower locally in this slice. Level 7 will supply an ordered predecessor
child reduction and the fallback for the cumulative dispatcher.
[Full trace method and environment checks][traceenv] ·
[Literal substitution][subst] · [Level 8 dispatcher and wrapper][dispatcher]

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

`Level8.Inference.Thms` exposes checked axiom and theorem instantiation,
hypbox expansion, common-disjunct resolution, PEQUAL-to-IFF/EQUAL
conversion, PEQUAL transitivity under an optional common disjunct, and
PEQUAL commutation without a disjunct. EqTrace can use
`ConstantContradiction.witness_accepted` after supplying a checked
disjoined EqTrace relation with the same hypbox and endpoints. This
closes IFF between quoted NIL and quoted T using
`RW.EQTRACE-CONTRADICTION-LEMMA1`, or EQUAL between unequal quotes using
primitive EQUAL evaluation and `THEOREM-NOT-T-OR-NOT-NIL`. The result
proves the exact nonempty hypbox formula. [Endpoint test][contradiction] ·
[Upstream builder][eqbuild]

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
adds per-node checks for `UREWRITE-RULE` and `CREWRITE-RULE`; the eleven
implemented tags take its default success arm. [Wrapper][wrapper] ·
[Dispatcher][dispatcher] · [Trace proof contract][trace-builder] ·
[CCStep proof contract][ccstep-contract] · [Trace environment][traceenv]

## Remaining cases and implementation partitions

The pinned `RW.TRACE-STEP-OKP` dispatcher has 19 cases. Eleven have
recursive typed compilation and guard-to-witness proofs in this draft.
The remaining eight need the following typed work. [Pinned dispatch][traceenv]

| Work | Exact trace methods | Acceptance and proof work |
| --- | --- | --- |
| Rewrite rules | `UREWRITE-RULE`, `CREWRITE-RULE` | Share typed rule and substitution validation, first-match maps, and the exact source pattern-match/submap check. Validate theorem membership of the rule clause and instantiation in the live context. Conditional rules also reconstruct ordered hypothesis proofs under the hypbox. This is shared work for Levels 9 and 10. [Unconditional recognizer][urewrite-guards] · [Conditional recognizer][crewrite-guards] |
| Rewrite-driven IF | `UREWRITE-IF-SPECIALCASE-SAME`, `UREWRITE-IF-GENERALCASE`, `CREWRITE-IF-SPECIALCASE-SAME`, `CREWRITE-IF-GENERALCASE` | Start with the unconditional cases for Level 9. Reuse the local IF derivations, then validate conditional branch hypboxes and child modes for Level 10. [Unconditional IF][urewrite-if] · [Conditional IF][crewrite-if] |
| Ground evaluation | `GROUND` | Port the pinned generic evaluator, with a definition environment tied to actual axiom membership and a witness for computed ground results. The existing primitive evaluator provides a starting point. [Recognizer][ground] |
| Assumptions | `ASSUMPTIONS` | Validate the embedded EqTrace against the exact hypbox, reverse its endpoints as required by the recognizer, and use the checked disjoined equality or IFF witness. [Recognizer][assumptions] |

EqTrace has its own eight-case dispatch. The local NIL/T form covers
one `NEGATIVE-IFF` leaf. The remaining EqTrace work can be split
independently from the rule and IF trace partitions. [EqTrace dispatch][eqtrace]

| Work | Exact EqTrace methods | Open proof work |
| --- | --- | --- |
| Hypothesis selection | `PRIMARY`, `SECONDARY`, `DIRECT-IFF`, general `NEGATIVE-IFF` | Check which ordered hypothesis generates the exact EqTrace, and construct its disjoined equality or IFF using the recognized negative encoding. |
| Composition and order | `TRANS1`, `TRANS2`, `TRANS3`, `WEAKENING` | Port the three endpoint arrangements, including symmetry for the shared-left and shared-right cases, and prove the source ordering check. Compose the selected mode and lift equality into IFF only when the source permits it. |
| Contradiction closure | Four endpoint arms after EqTrace compilation | The two constant arm witnesses are available. The complementary equality and IFF arms still need negative-term standardization and checked refutation of the exact relation. |

For typed CCSteps, the open and quoted-closed chain sufficiency
theorem composes the recursive trace compiler with checked literal
substitution and goal regrouping. Nonquoted obvious heads and the
restricted contradiction leaf still rely on the final Level 1 check
in `RuleAppeal.lower`. Their guard-to-witness proofs and general EqTrace
integration remain open. The cumulative dispatcher needs the Level 7
fallback and a proof of preserving the ordered predecessor children
under reduction.

## Raw codec obligations

The branch starts after projection to Lean `Term`, `Formula`,
`Hypbox`, `Trace`, `Eqtrace`, and `RuleAppeal`. Source correspondence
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

Source-positive completeness for Level 8 requires both the typed work
and the raw bridge, including the actual adapter and expanded global
obligation check. Historical replay is outside this development.

## Verification

The warnings-strict Lake targets `+Silmaril.Logic.Milawa.Level1.Tests`,
`+Silmaril.Logic.Milawa.Level8.Congruence.Tests` and
`+Silmaril.Logic.Milawa.Level8.Tests` cover checkable witnesses, including
nested IF, transitivity, weakening, force and recursive congruence
through both entry points. Fixtures check forced-goal ordering and deduplication,
both output modes, non-T truthy constants, the three NOT cases,
unconstrained NOT extras, and missing context facts. CCStep fixtures
cover a split-hypbox open step with both roles, a three-step closed
chain, shared residual and forced conclusions in the positional
adapter, and first-match lookup. The public
witness theorems are audited in the fixture with `#print axioms`.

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
