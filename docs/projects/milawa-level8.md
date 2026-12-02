# Milawa Level 8 trace and CCStep witnesses

This port uses the `Term`, `Formula`, `Context`, `Level.Refines` and
`Level1.Derives` API from [#7005](https://github.com/hiloopai/silmaril-lean/pull/7005).
Its two local rule entry points are `RW.CCSTEP-LIST-BLDR` and
`RW.COMPILE-TRACE`. They use actual Milawa formulas. A literal is
`PNOT*(PEQUAL*(term, (QUOTE NIL)))`. A nonempty clause is that literal
sequence folded into the right-associated Level 1 disjunction. [Term formula][term] ·
[Clause formula][clause]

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
| Trace compiler | `FAIL` with equal endpoints, `BETA-REDUCTION` with the exact simultaneous substitution result, or `FORCE` in IFF mode with quoted T as the RHS. All are leaves with NIL extras. | Reflexivity for `FAIL`, the Level 1 beta rule followed by the IFF or EQUAL conversion for beta, or the exact ordered forced child for `FORCE`. |

Source CCStep lists start at the terminal step and unwind toward the
original goal. The head may be closed. Every subsequent step requires
the preceding exact original goal as its residual. The checker requires a
residual child first when the header step is open, then the
last-occurrence deduplication of all forced formulas. The builder searches
only the forced segment for a force witness. The typed guard lemmas state
these exact field constraints, including context arities and trace shape.
`accepts_iff` separately characterizes success using the checked children
and the generated Level 1 witness. [Low CCStep builders][ccbuilder] ·
[FAIL and beta guards][leaf] · [FORCE guard][force] ·
[Negative IFF guard][negiff] · [Contradiction kind][contradiction] · [Term order][order]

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
| IFF beta and reflexivity | Theorem formulas `THEOREM-IFF-FROM-PEQUAL` and `THEOREM-REFLEXIVITY-OF-IFF` |
| EQUAL trace and quoted objects | Axiom formulas `AXIOM-REFLEXIVITY`, `AXIOM-EQUAL-WHEN-SAME`, and `AXIOM-T-NOT-NIL` where used |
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

For the remaining ordinary traces, the main interfaces are contextual
function and applied-lambda congruence (including
`BUILD.LAMBDA-PEQUAL-BY-ARGS` and
`BUILD.DISJOINED-LAMBDA-PEQUAL-BY-ARGS`), the Level 4
`RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA1` and `LEMMA2` rule-instantiation
paths, IF rewrite builders, and the definition-backed ground evaluator.
Each needs exact typed inputs and a checked same-context Level 1 result.
`CLAUSE.SUBSTITUTE-IFF-INTO-LITERAL-BLDR` and its disjoined form already
lower locally in this slice. Level 7 will supply an ordered predecessor
child reduction and the fallback for the cumulative dispatcher.
[Full trace method and environment checks][traceenv] ·
[Literal substitution][subst] · [Level 8 dispatcher and wrapper][dispatcher]

## Independent trace steps

`Silmaril.Logic.Milawa.Level8.TraceStep.Thms` exposes checked, executable
constructors over the shared `TraceHeader` fields. The constructor types
encode the source tag, ordered child count and NIL extras. Each theorem
establishes Level 1 acceptance of the *specific appeal it constructs*.
The premises are the typed source field guard, already checked child
appeals in the same context, and the applicable source wrapper facts.
The proof uses the actual Level 1 rules to justify all new nodes.

| Constructor | Sufficient inputs |
| --- | --- |
| `TRANSITIVITY` | Both children have the parent's hypbox and mode and their endpoints join exactly. The context has the selected relation arity and the exact `THEOREM-TRANSITIVITY-OF-IFF` or `THEOREM-TRANSITIVITY-OF-EQUAL` clause. The witness applies the instantiated theorem twice, with the common disjunct when present. [Recognizer][trans-guard] · [Compiler][trans-build] · [EQUAL theorem][equal-trans] |
| `WEAKENING` | The child has an empty hypbox and exactly the parent's endpoints and mode. A nonempty target hypbox gives one `EXPANSION`; an empty target preserves the input appeal. [Recognizer][weaken-guard] · [Compiler][weaken-build] |
| Constant EqTrace refutation | The hypbox is nonempty. A checked disjoined EqTrace relation has either IFF between quoted NIL and quoted T, or EQUAL between unequal quotes. The context supplies `RW.EQTRACE-CONTRADICTION-LEMMA1` or `THEOREM-NOT-T-OR-NOT-NIL`, respectively, and the selected binary arity. The unequal-quote branch uses Level 1 `BASE-EVAL` for EQUAL. The output proves the exact hypbox formula. [Endpoint test][contradiction] · [Upstream builder][eqbuild] |

The checked theorem-instantiation, hypbox expansion and common-disjunct
resolution functions in `Level8.Inference.Thms` can be reused by the
Level 9 unconditional and Level 10 conditional rewrite proofs. The
constant-refutation constructor starts after EqTrace compilation has
established the relation. A recursive decoder and compiler must still
validate EqTrace structure, ordering, children and hypothesis membership.

The existing `ruleLevel` entry point remains restricted to
`FAIL`, `BETA-REDUCTION`, `FORCE`, and the documented NIL/T
`NEGATIVE-IFF` leaf in CCSteps. The independent constructors above
still need wiring into a recursive trace representation and that entry
point. The entry point's final Level 1 check establishes soundness for
the original slice. The new constructor theorems establish sufficiency
directly for the stated guards and context facts.

## Remaining cases and implementation partitions

The pinned `RW.TRACE-STEP-OKP` dispatcher has 19 cases. Three are in
`ruleLevel` and two have independent guard-to-witness constructors.
The other 14 need the following local work. [Pinned dispatch][traceenv]

| Work | Exact trace methods | Acceptance and proof work |
| --- | --- | --- |
| Rewrite rules | `UREWRITE-RULE`, `CREWRITE-RULE` | Share typed rule and substitution validation, first-match maps, and the exact source pattern-match/submap check. Validate theorem membership of the rule clause and instantiation in the live context. Conditional rules also reconstruct ordered hypothesis proofs under the hypbox. This is shared work for Levels 9 and 10. [Unconditional recognizer][urewrite-guards] · [Conditional recognizer][crewrite-guards] |
| Congruence | `EQUIV-BY-ARGS`, `LAMBDA-EQUIV-BY-ARGS` | Require ordered equality children with the same hypbox and the source function or lambda-body/formals identity. Prove named and applied-lambda congruence and the output-mode conversion. [Recognizers][congruence] |
| Direct IF and truth rewrites | `IF-SPECIALCASE-NIL`, `IF-SPECIALCASE-T`, `NOT`, `NEGATIVE-IF` | Port exact condition/result and ordered child checks. Instantiate the source IF and NOT facts and prove conversion between propositional equality, EQUAL and IFF. [Recognizers][basic-if] |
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

Source-positive completeness for the entire checker still needs all
these constructors and their producer theorems, the raw object codec,
the public `LEVEL8.PROOFP` adapter with exact definition-list and axiom
membership checks, its expanded obligations, and the cumulative Level 7
fallback. No replay evidence is used for any of these local theorems.

## Verification

`Silmaril.Logic.Milawa.Level8.Tests` checks nontrivial beta rewriting in
each hypbox layout, the obvious RHS forms, left and right contradiction
hypotheses, and a terminal force followed by an ordinary step. It
exercises the standalone trace rule, proves Level 1 derivability through
the contract, and rejects wrong extras, subtraces, arities, ordered
children and missing contextual facts. The fixture also applies the guard-to-witness theorems for
both relation modes, weakening, and both constant contradiction kinds.
It rejects reversed transitivity children, mismatched mode/hypbox,
an already disjoined weakening child, equal quotes, and an empty
contradiction hypbox. The public theorem audits run in the same fixture. A targeted build is
`lake build --wfail +Silmaril.Logic.Milawa.Level8.Tests`.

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
