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

This is typed source-field coverage for the stated leaf fragment.
The raw object codec, the other 16 trace methods, general eqtrace
validation, and correspondence with execution of the upstream Lisp
dispatcher remain open. The standalone `LEVEL8.PROOFP` adapter also needs
exact definition-list validation and membership in axioms, its expanded
obligations, and an integration with the cumulative Level 7 fallback.
The test context supplies only the displayed source facts and fixture
premises. The branch does not establish that every source-positive appeal
has a generated witness across the complete source checker.

## Verification

`Silmaril.Logic.Milawa.Level8.Tests` checks nontrivial beta rewriting in
each hypbox layout, the obvious RHS forms, left and right contradiction
hypotheses, and a terminal force followed by an ordinary step. It
exercises the standalone trace rule, proves Level 1 derivability through
the contract, and rejects wrong extras, subtraces, arities, ordered
children and missing contextual facts. The public theorem audits run in
the same fixture. A targeted build is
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
