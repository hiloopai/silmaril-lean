# Milawa Level 4

The pin is ACL2 **8.7** at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
The dispatcher has 34 live local method arms and delegates other tags to
`level3.step-okp`. Each node's children are recursively checked at Level 4.
The two commented auxiliary negative cases contribute no live arms.
The local modules start from the typed appeal view. [Dispatcher][dispatcher] · [Recursion][recursion]

| Pinned source file | SHA-256 |
| --- | --- |
| [`levels/level4.lisp`][dispatcher] | `09ccceeeb997eab7bbcacce0607d0e93664ca838a8a82cac9ad5a0f79f1d124b` |
| [`defderiv/context.lisp`][obligations] | `c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919` |
| [`clauses/aux-split-support.lisp`][positive] | `8ed56d0c0b7c4560910d3000af39b1d92e6d582ae44593f476d3ce48a68980a7` |
| [`clauses/update-clause-bldr.lisp`][updates] | `7bb1cb15d636d90cb3236ab5cdc16d27eaaebfb100101dc7635cf6aa5fee4bbe` |
| [`build/pequal.lisp`][substitution] | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |
| [`rewrite/rulep.lisp`][rules] | `521c9d758f0873266a15de6936e58efa7c54af463d73242563668548e76db987` |
| [`logic/substitute-term.lisp`][sigma] | `3476bff1324fb93a897379272549cefbfa1da9de7fa3aee5bb964c2e90a3035f` |
| [`rewrite/traces/crewrite-rule-compiler.lisp`][trace] | `6aea7da0fc0a5c2109bbc9df26e2e669e567d3d8cf83e63d64d68b02452622ef` |

## Wrapper context gate

Import `Silmaril.Logic.Milawa.Level4.Wrapper.Thms` for the context part of
`level4.proofp`. `Wrapper.check_iff` characterizes this gate independently
of tree checking. It compares the first arity bindings for `NOT`, `EQUAL`,
`IFF` and `IF` with 1, 2, 2 and 3 respectively. It requires six distinct
formulas in the axiom table and twenty-nine in the theorem table. Formula
membership is syntactic. The source tests the gate once in the wrapper,
including when every method in the proof belongs to an earlier level.
[Level 4 wrapper][wrapper] · [Level 3 wrapper][level3-wrapper]

The builder tables record direct axiom and theorem uses from `defderiv`
proofs and inherit memberships from their builder calls. Explicit
`defobligations` registrations add their listed formulas and the formulas
in the named builders' tables. Reading the pinned source registrations
gives five axiom and nineteen theorem memberships inherited from Level 3.
The new axiom is `definition-of-not`. The ten new theorems are listed below.
`Wrapper.addedAxioms` and `Wrapper.addedTheorems` give their formulas.
[Obligation expansion][obligations] · [Level 4 registration][registration]

- `clause.cases-lemma`.
- `clause.theorem-aux-split-positive` and `clause.theorem-aux-split-negative`.
- `clause.theorem-standardize-equal-nil-x`, `clause.theorem-standardize-equal-x-nil`,
  `clause.theorem-standardize-iff-nil-x` and `clause.theorem-standardize-iff-x-nil`.
- `rw.crewrite-rule-lemma`.
- `theorem-if-redux-nil` and `theorem-if-when-same`.

`Wrapper.Facts.caseSplit` projects the exact `clause.cases-lemma`
membership and the first-binding `IF` arity from this gate.
`CaseSplit.derives_from_wrapper` uses that projection for both case-splitting
rules. [Case-splitting rules](milawa-level4-case-split.md)

## Auxiliary split rules

Import `Silmaril.Logic.Milawa.Level4.AuxSplit.Thms` for four local rules.
Let `L(t)` be `¬(t = 'NIL)` with object-language `PEQUAL*`. For terms
`x`, `y`, `z`, the two positive branch formulas are
`A = L(NOT(x)) ∨ L(y)` and `B = L(x) ∨ L(z)`. Write
`R = L(IF(x,y,z))`. The negative branch formulas are
`A′ = L(NOT(x)) ∨ L(NOT(y))` and `B′ = L(x) ∨ L(NOT(z))`, with
`R′ = L(NOT(IF(x,y,z)))`. [Positive builders][positive] · [Negative builders][negative]

| Method | Claim | Child conclusions in order |
| --- | --- | --- |
| `CLAUSE.AUX-SPLIT-POSITIVE-BLDR` | `R` | `A`, `B` |
| `CLAUSE.AUX-SPLIT-POSITIVE-2-BLDR` | `R ∨ P` | `A ∨ P`, `B ∨ P` |
| `CLAUSE.AUX-SPLIT-NEGATIVE-BLDR` | `R′` | `A′`, `B′` |
| `CLAUSE.DISJOINED-AUX-SPLIT-NEGATIVE-BLDR` | `P ∨ R′` | `P ∨ A′`, `P ∨ B′` |

The local guards require NIL extras, exact syntactic matching, and just the
two ordered children. The generated recognizers consult the arity table
only for separately supplied term or formula premises, so these proof-only
local rules make no arity tests. `AuxSplit.sourceOk_iff` proves this
characterization. For every local acceptance, `AuxSplit.derives` proves
the exact claim from the wrapper gate and contextual Level 1 derivations
of the children. `AuxSplit.witness` yields a checked Level 1 appeal in that
same context. [Generated recognizer][generator]

`Silmaril.Logic.Milawa.Level4.SplitExtensions.Thms` adds three auxiliary
split rules. `CLAUSE.AUX-SPLIT-POSITIVE-1-BLDR` checks the claim
`(R ∨ P) ∨ Q` with children `(L(NOT(x)) ∨ (L(y) ∨ P)) ∨ Q` and
`(L(x) ∨ (L(z) ∨ P)) ∨ Q`, in that order. Its derivation reassociates
the children and uses the positive split with tail `P ∨ Q`.
[Positive split 1][positive-one]

`CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA1-BLDR` replaces `L(b)` with
`L(a)` in `(L(b) ∨ P) ∨ Q`. `CLAUSE.AUX-SPLIT-DOUBLE-NEGATE-LEMMA2-BLDR`
does so in `L(b) ∨ P`. Both take the original disjunction first and
`IFF(a,b) = 'T` second. The witnesses use the checked Level 3 disjoined
builders in the same context. All three guards require NIL extras and
have no local arity-table checks. [Double-negate builders][double-negate]

## Literal replacement rules

Import `Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Thms` for the four
equality-based default split and clause update rules. They use the same
two ordered patterns, with distinct method tags. [Default split][defaults] · [Clause update][updates]

| Methods | Claim | Child conclusions in order |
| --- | --- | --- |
| `CLAUSE.AUX-SPLIT-DEFAULT-2-BLDR` and `CLAUSE.AUX-UPDATE-CLAUSE-LEMMA1-BLDR` | `L(a) ∨ P` | `P ∨ L(b)`, `a = b` |
| `CLAUSE.AUX-SPLIT-DEFAULT-1-BLDR` and `CLAUSE.AUX-UPDATE-CLAUSE-LEMMA2-BLDR` | `(L(a) ∨ P) ∨ Q` | `P ∨ (L(b) ∨ Q)`, `a = b` |

All four local guards require NIL extras. The equality orientation and the
disjunction association are exact. The builders instantiate the inherited
`theorem-substitute-into-not-pequal` membership under the wrapper and move
the replaced literal to the required position using Level 1 propositional
rules. `sourceOk_iff`, `derives` and `witness` give the local contracts.
[Substitution theorem][substitution]

## Conditional rewrite trace rules

`RewriteTrace.sourceOk_iff` characterizes the two typed `RW.COMPILE-CREWRITE-RULE-TRACE-LEMMA`
guards. Lemma 1 takes a rule and a substitution. Lemma 2 takes those and a
prefix formula, which must pass the live arity check even with no children.
`Extras.rewriteTrace` carries these fields. The guard requires the exact
unsubstituted rule clause in `ctx.theorems`. It arity-checks the rule's
binary relation, all hypothesis terms, both sides of the rule, the
critical terms, and every substitution value. Syntax restrictions require
only term syntax. Sigma uses simultaneous, first-match substitution,
including when keys repeat. [Rule recognizer][rules] · [Sigma recognizer][sigma]

If the substituted hypotheses are `h₁, …, hₙ`, the expected child
conclusions are `IFF(h₁,'T) = 'T, …, IFF(hₙ,'T) = 'T` in that order.
Lemma 2 prefixes each child and the conclusion with the same `P ∨`.
The conclusion uses the rule's binary relation on the substituted left
and right terms. Witnesses instantiate the live rule theorem, apply
`rw.crewrite-rule-lemma` to the checked hypotheses and discharge them in
order. [Lemma 1 guard][trace-one] · [Lemma 2 guard][trace-two]

## Recursive checker and predecessor interface

`Silmaril.Logic.Milawa.Level4.Thms` exposes the typed checker for all 34
active local methods, including the [cutoff](milawa-level4-limsplit-cutoff.md)
and the [case-splitting rules](milawa-level4-case-split.md). The exact tags
are listed in source order in `Level4.dispatch`. Other methods delegate to
`Level3.step`, and every immediate child is checked recursively by Level 4.
The wrapper checks its context once. `Level4.SourceContext.toLevel3` proves
that the same context has all the inherited Level 3 memberships and
first-binding arities needed by `Level3.step_derives`.

`Level4.step` checks a single node from its method, conclusion, ordered
immediate child conclusions, and `Level4.Extras`. `Level4.step_derives`
takes `SourceContext ctx`, a successful local step, and derivations of
those immediate child conclusions in `ctx`. It returns `Level1.Derives ctx`
for the conclusion. Higher levels can delegate the local step and check
the descendants at their active level. [Dispatcher][dispatcher]

`Level4.step_iff_source` and `Level4.accepts_iff_source` describe typed
acceptance. `Level4.checked_witness` gives a checked Level 1 appeal in the
supplied context with the same conclusion. `Level4.check_sound` gives
validity under explicit `Level1.Compatible` and `Context.Satisfies`
assumptions. The checker evaluates the local guards and context gate
independently of the witness proofs.

The factor lemmas preserve the equality orientation, child order, and
common disjunct, and check the unused IF branch's arity. The named-call
congruence rules check the full conclusion and one ordered EQUAL row per
argument, including an empty row list for nullary calls. The arbitrary
formula rule takes one child, the non-NIL literal of the formula's compiled
singleton clause. The compiler translates formula negation and disjunction
to their respective IF terms. [Factor][factor] · [Congruence][congruence] · [Formula compiler][compiler]

This correspondence starts with typed appeals, terms, and contexts. Raw
Lisp decoding, admitted-event evaluator correspondence, and checker switch
execution are outside its scope.

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level4.Tests +Silmaril.Logic.Milawa.Level4.RewriteTrace.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level4/Tests.lean
```

[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L47-L113
[recursion]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L198-L228
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L337-L347
[level3-wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level3.lisp#L370-L381
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L840-L994
[registration]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L116-L171
[positive]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L94-L202
[positive-one]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L173-L186
[double-negate]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L63-L87
[negative]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L205-L289
[generator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L436-L451
[defaults]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split-support.lisp#L412-L439
[updates]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/update-clause-bldr.lisp#L88-L111
[substitution]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L112-L120
[rules]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/rulep.lisp
[sigma]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/substitute-term.lisp
[trace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp
[trace-one]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp#L376-L409
[trace-two]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/traces/crewrite-rule-compiler.lisp#L648-L688
[factor]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/factor-bldr.lisp
[congruence]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp
[compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/compiler.lisp
