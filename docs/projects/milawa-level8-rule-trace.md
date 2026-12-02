# Milawa Level 8 rewrite-rule traces

The local rule trace API shares `Rule`, `Hypothesis`, the exact rule-clause
formula, and the rule shape and environment validators with
[#7045](https://github.com/hiloopai/silmaril-lean/pull/7045). It uses the
trace header, hypbox, and inference API from
[#7023 at 9572aa05b1](https://github.com/hiloopai/silmaril-lean/commit/9572aa05b17920772258084b4b809f1dfbf4367b).

## Matching and environment

`RuleTrace.Match.Thms` relates the executable `patmatch` and `submap` to
`PatternInstance`. The matcher threads its bindings from left to right,
prepends newly bound variables, compares repeated variables against their
first binding, and rejects applied lambda patterns. A variable may bind
an applied lambda target. Every pattern variable needs an explicit
binding, including a variable whose image is itself. `submap` compares
the first lookup in both maps for each key in the match result. The right
endpoint and conditional hypotheses use Milawa's simultaneous
first-match substitution, which substitutes only into the actuals of
an applied lambda. [Pattern matcher][patmatch] · [Submap][submapp] ·
[Substitution][substitute]

`Application.fieldsOk_iff` characterizes rule and substitution shape,
mode compatibility, exact left matching and the instantiated right
endpoint. `Application.environmentOk_iff` states rule arities, exact
membership of `Rule.formula` in the theorem list, and arities for every
substitution entry, including shadowed entries. Restrictions are
checked for syntax by `Rule.shapeOk`. Critical hypotheses also have
arity checks. Executing the rule's metadata and deciding whether to
apply a rule belong to the upstream rewriter.
[Rule shape and arity][rule-arity] · [Rule clause][rule-clause] ·
[Theorem membership][rule-env]

## UREWRITE-RULE

The local entry fixes the method, two-element extras tuple and NIL
subtraces. `Application.unconditionalGuard_iff` adds the parent header
checks and requires an empty rule hypothesis list.
`Application.outputGuard_iff` separately checks the selected source
conversion facts. The compiler instantiates the exact rule theorem,
expands by the parent hypbox when present, and converts the rule's
non-NIL relation to equality with T using
`THEOREM-EQUAL-NIL-OR-T` or `THEOREM-IFF-NIL-OR-T`. In IFF mode an EQUAL
rule continues with `THEOREM-IFF-FROM-EQUAL`. `Application.unconditional_accepted`
establishes acceptance of the specific appeal in the same context.
[Recognizer and environment guard][urec] · [Compiler][ucomp] ·
[EQUAL conversion][equal] · [IFF conversion][iff] · [EQUAL to IFF][iff-from-equal]

## CREWRITE-RULE

`ConditionalStep.headers_match_iff` states the source child equations.
Each instantiated rule hypothesis contributes one ordered child whose
LHS is that hypothesis, whose RHS is quoted T, and whose IFF mode and
hypbox are exact. Repeated hypotheses retain their positions. The
empty hypothesis list has zero children and is allowed by the source
conditional recognizer. [Recognizer and environment guard][crec]

`ConditionalStep.childrenGuard_iff` requires the exact ordered child
formulas and a checked Level 1 forest in the same context.
`ConditionalStep.reconstruct_accepted` proves that reconstruction
instantiates the rule clause, expands it under the parent hypbox,
then discharges each negative hypothesis literal using an instance of
`RW.CREWRITE-RULE-LEMMA` and the corresponding IFF child. This gives the
non-NIL relation under the exact hypbox. `ConditionalStep.compile_accepted`
then applies the selected result conversion. The hypothesis lemma and
its NOT and IFF arities are needed when the child list is nonempty.
[Hypothesis lemma][hyp-lemma] · [Unboxed builder][c-plain] ·
[Boxed builder][c-disjoined] · [Compiler][ccomp]

## Boundary and verification

The local API begins with the typed header and decoded extras. Symbol
packages, map and tuple cons shapes, and the full public wrapper's
definition, arity-table and expanded global obligation checks belong to
the raw adapter. The typed guard checks rule data independently of
compiler construction. The local compiler instantiates before converting
the relation, which gives the same target formula as the pinned builder.
The recursive dispatcher uses these local entries in both Level 8 paths.
For CREWRITE-RULE it supplies the recursively checked appeals in child
order. Its forced list merges each child's forced formulas in the source
right-recursive order before the rule entry points deduplicate premises
by last occurrence. Repeated hypotheses still supply separate proof
arguments to the rule compiler. [Recursive contracts](milawa-level8.md#congruence-and-remaining-builder-interfaces)

The strict tests and axiom audit run with

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level8.RuleTrace.Tests \
  +Silmaril.Logic.Milawa.Level8.RuleTrace.Conditional.Tests \
  +Silmaril.Logic.Milawa.Level8.RuleTrace.IntegrationTests
```

## Source pin

ACL2 8.7 commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
SHA-256 digests are for the files under `books/projects/milawa/ACL2`.

| File | SHA-256 |
| --- | --- |
| [`rewrite/traces/urewrite-recognizers.lisp`][urec] | `0e8808fc606bd822792ea02d787ab34db0271977aa14179f6854cf69fa8057ae` |
| [`rewrite/traces/urewrite-compilers.lisp`][ucomp] | `efc81d0ac10fca9bf70907798fd9b8c29d6df028ed56952dbfdbe5072cc81440` |
| [`rewrite/traces/crewrite-recognizers.lisp`][crec] | `ca0d689e23388880bbafce339c64df5ca44325d863094a3c0868b3fffabb816f` |
| [`rewrite/traces/crewrite-rule-compiler.lisp`][ccomp] | `6aea7da0fc0a5c2109bbc9df26e2e669e567d3d8cf83e63d64d68b02452622ef` |
| [`logic/patmatch-term.lisp`][patmatch] | `7a375d5ecc02d654bd645cf427893fe437aae821bda8e696766bee9b99ac151b` |
| [`utilities/utilities.lisp`][submapp] | `725b7c853fa333b3e9696a09d6cf003e96c1d8aef1abe352077379ac47f1e3cb` |
| [`logic/substitute-term.lisp`][substitute] | `3476bff1324fb93a897379272549cefbfa1da9de7fa3aee5bb964c2e90a3035f` |
| [`rewrite/rulep.lisp`][rule-clause] | `521c9d758f0873266a15de6936e58efa7c54af463d73242563668548e76db987` |
| [`build/equal.lisp`][equal] | `8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1` |
| [`build/iff.lisp`][iff] | `53f9f2fb744ec904b9c59c51a28181646025cf59602aba0b8a5514827bc307c2` |

[urec]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/urewrite-recognizers.lisp#L130-L176
[ucomp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/urewrite-compilers.lisp#L180-L254
[patmatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/patmatch-term.lisp#L41-L103
[submapp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp#L2843-L3003
[substitute]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/substitute-term.lisp#L155-L197
[rule-arity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L153-L193
[rule-clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L273-L298
[rule-env]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp#L368-L373
[equal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp#L63-L85
[iff]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/iff.lisp#L421-L440
[iff-from-equal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/iff.lisp#L886-L939
[crec]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-recognizers.lisp#L163-L219
[hyp-lemma]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp#L61-L94
[c-plain]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp#L244-L272
[c-disjoined]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp#L499-L533
[ccomp]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp#L783-L826
