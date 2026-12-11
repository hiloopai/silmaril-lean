# Milawa Level 8 argument congruence

`Silmaril.Logic.Milawa.Level8.Congruence.Thms` lowers
`EQUIV-BY-ARGS` and `LAMBDA-EQUIV-BY-ARGS` to the Level 1 API from
[#7005](https://github.com/hiloopai/silmaril-lean/pull/7005). It uses the shared
trace headers, hypbox formulas, and inference combinators from the
[#7023 recursive compiler revision](https://github.com/hiloopai/silmaril-lean/commit/9572aa05b17920772258084b4b809f1dfbf4367b).

## Typed guard and proof contract

- `Step.recognizes_iff` characterizes the method, application shape, and NIL
  extras. The sides have the same named function or identical ordered lambda
  formals and body. The left and right argument lists are precisely the
  ordered projections of the children. Every child has EQUAL mode and the
  parent's exact left and right hypothesis lists. The parent can select EQUAL
  or IFF. [Recognizers][recognizers]
- `Step.sourceGuard_iff` adds local syntax and arity validation for the parent
  and immediate child headers. `Step.source_arities` identifies the named
  function's registered arity with the child count and, for a lambda, identifies
  the formal count with the actual and child counts. Both counts may be zero.
  Lambda syntax checks formal uniqueness, the body's scope, and the arities of
  calls in the body and actuals. [Term syntax][terms] · [Trace arities][atbl]
- `Step.reductionGuard_iff` states the exact arity and formula membership
  requirements of the recipe below. `Step.childrenGuard_iff` requires
  Level 1 acceptance of the input forest with exactly the ordered child
  conclusions. `Step.reduce_spec` characterizes successful returns.
  `Step.reduce_accepted` proves that the returned appeal checks under the
  supplied context with exactly the target trace formula. `Step.derives`
  gives contextual Level 1 derivability. The constructor checks the incoming
  forest and builds the appeal directly. Its proof justifies the generated
  Level 1 nodes. [Trace formula][trace-formula] · [Source compilers][compilers]

## Level 1 recipes

Each EQUAL child has the source relation `(EQUAL a b) = T`. Convert it to
propositional equality using `THEOREM-NOT-T-OR-NOT-NIL` and
`AXIOM-EQUAL-WHEN-DIFF`. For a named call, construct the Level 1
`FUNCTIONAL-EQUALITY` clause with the ordered negative propositional equality
premises, then discharge those premises in order. With zero arguments, the
Level 1 clause is the call equality itself.
[Child conversion and named builder][equal] · [Level 1 rule][functional]

For a lambda, use simultaneous dual substitution into the identical body.
Variables select their paired actuals, quoted terms use
`AXIOM-REFLEXIVITY`, and calls apply the named congruence construction.
For nested lambdas, first prove the actuals equal in the caller's scope, then
use those equalities as fresh bindings for that lambda's closed body. Two
Level 1 `BETA-REDUCTION` appeals connect the applications to their respective
substituted bodies. Use `THEOREM-COMMUTATIVITY-OF-PEQUAL` and
`THEOREM-TRANSITIVITY-OF-PEQUAL` to join them.
[Lambda builders][lambda] · [Propositional equality facts][pequal]

Convert the result to EQUAL with `AXIOM-EQUAL-WHEN-SAME`. IFF mode continues
with `THEOREM-IFF-FROM-EQUAL`. Every inference under a nonempty hypbox preserves
its exact disjunct, including its left/right grouping. The recipe uses uniform
Level 1 constructions on reflexive endpoints as well. Its explicit gates are
binary EQUAL, binary IFF in IFF mode, and the formula memberships for the
selected recipe. The source compiler proof assumes both binary arities for
both modes, and its local step environment dispatcher returns true for both
tags. [EQUAL output][equal-out] · [IFF output][iff] ·
[Compiler arity hypotheses][compilers] · [Environment dispatcher][environment]

## Boundary

The input starts at decoded `Term`, `Hypbox`, `TraceHeader`, and `Kind`
values. It covers both tag values, both parent modes, the parent extras,
both endpoints, and the ordered immediate child field projections.
Raw ACL2 symbol packages, cons/list shape, Boolean encoding, global
arity-table and definition-list validation, and recursive trace checks
belong to the decoder and trace compiler. Child methods, extras, and
descendants are outside the parent recognizers' field tests. The caller
supplies their ordered Level 1 appeals, including any proof obligations
recursive compilation introduced.
The [recursive Level 8 compiler](milawa-level8.md#congruence-and-remaining-builder-interfaces)
calls the local witness with the recursively compiled child appeals.
[Trace record and recursion][trace-record] · [Level 8 dispatcher][dispatcher]

## Verification

Run standard Lean tests and the public theorem axiom audit with

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level8.Congruence.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level8/Congruence/Tests.lean
```

The tests check named and nested lambda appeals in both modes, with empty
and split hypboxes, plus nullary applications. They reject changed arities,
methods, extras, child orders, modes, hypboxes, lambda formals and bodies,
and missing context facts or unchecked child proofs.

## Source pin

ACL2 8.7 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
These SHA-256 digests are for the exact source files under
`books/projects/milawa/ACL2`.

| File | SHA-256 |
| --- | --- |
| [`rewrite/traces/basic-recognizers.lisp`][recognizers] | `5a5827d1798e0adc720f123beb5d712217823340543472d313f5d7eb6c5386a8` |
| [`rewrite/traces/basic-compilers.lisp`][compilers] | `6ace4f82fdbf5c8bffad6d7eaa77f9c703a6886930e6a935928334dc4fa301e3` |
| [`rewrite/traces/tracep.lisp`][trace-record] | `ae8862e51e118815b8844d2f0e4a35a9179683aa3a308b377d14b8c763848353` |
| [`rewrite/traces/trace-okp.lisp`][environment] | `eba67937bbe28189af4940ed0121773131b6159ef9f0349c4ed1ef666a95e354` |
| [`logic/terms.lisp`][terms] | `145434e59eb3abec1b3de18bbed8e73ae1e220eb4b26ed83791221f1d9c2705b` |
| [`build/lambda.lisp`][lambda] | `a2bb04ac6b5998c18ca61ca176cb2b1b70cb57828813bd36aee96c05ca86cb6e` |
| [`build/axioms.lisp`][axioms] | `346d8991d832c74e103f5746102caa410580c7d999afc9b39221424ebf4cd298` |
| [`build/equal.lisp`][equal] | `8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1` |
| [`build/iff.lisp`][iff] | `53f9f2fb744ec904b9c59c51a28181646025cf59602aba0b8a5514827bc307c2` |
| [`build/pequal.lisp`][pequal] | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |

[recognizers]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-recognizers.lisp#L100-L157
[compilers]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/basic-compilers.lisp#L248-L477
[terms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L327-L396
[atbl]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/tracep.lisp#L425-L485
[trace-formula]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/tracep.lisp#L595-L664
[functional]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/milawa2.lsp#L641-L674
[equal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp#L482-L515
[equal-out]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp#L107-L143
[lambda]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/lambda.lisp#L319-L363
[pequal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L42-L293
[iff]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/iff.lisp#L886-L939
[axioms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/axioms.lisp#L41-L59
[environment]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/trace-okp.lisp#L43-L81
[trace-record]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/tracep.lisp#L99-L163
[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level8.lisp#L42-L62
