# Milawa Level 11 FERTILIZE

Import `Silmaril.Logic.Milawa.Level11.Fertilize.Thms` for the typed validator
and the standalone checked transition. The source is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Level 11 interfaces](milawa-level11.md) · [Level 1 checker](milawa-level1.md) ·
[License](../../../NOTICES/milawa/LICENSE.md)

`Extras` represents the decoded `(target, replacement)` tuple.
`shapeOk` checks both terms, the presence of one of the two exact
`NOT(EQUAL(...))` hypotheses in the first clause, and the ordered
replacement clause followed by the unchanged tail. `envOk` checks both
extras against the context arities. The source replaces the first whole-term
match, traverses calls and lambda actuals, and keeps each lambda body in its
own scope. The guard allows an unchanged clause when the required hypothesis
is present. [Source guard][guard] · [Replacement traversal][replace]

`compileStep` checks the source transition and exact ordered current appeals,
and reads the source builder obligations from the same context. They are the
`EQUAL/2` and `NOT/1` arities, `axiom-reflexivity` in the axiom table,
and `tactic.fertilize-lemma1-helper`,
`theorem-commutativity-of-pequal`, `theorem-transitivity-of-pequal` and
`theorem-substitute-into-not-pequal` in the theorem table.
[Builder obligations][builder] · [Hypothesis theorem][hypothesis] ·
[Equality theorems][pequal]

The witness proves the old and changed terms equal under the disjunct
`¬(target = replacement)`. Function calls use Level 1 functional equality.
Lambda applications use beta reduction and a recursive pair of simultaneous
substitutions in the body. The witness transports each changed literal to
the old clause under that disjunct, then uses the selected negative equality
hypothesis and cut to discharge it. When both orientations occur, the
compiler uses the forward one. It constructs an ordered, checked Level 1
forest for the old goals, carrying the original tail appeals forward. [Replacement builder][replace-proof] ·
[Lambda equality][lambda] · [Clause update][update] · [Source compiler][compiler]

`compileStep_checked` certifies the resulting forest and its ordered goals.
`compileStep_derives` proves `Level1.Derives` in the input context for each
returned conclusion. `compileStepWith_complete` proves that the source guard,
exact ordered current conclusions, a checked current forest and the pinned builder
facts suffice to construct a witness. `compileStepWith_checked` states
the exact old goals, checked forest and preserved tail. The contracts
start at typed input and checked Level 1 children.

## Skeleton dispatch

`Tactic.fertilize` dispatches the typed guard. In the backward history the
compiler uses the `Fertilize.Environment` from `Wrapper.environment`.
`Wrapper.staticOk_iff` supplies the four theorem memberships and one
axiom membership above, with `EQUAL/2` and `NOT/1` from the fixed arities.
`Wrapper.fertilize_complete` proves the actual dispatcher returns an ordered
checked forest, with `prior.drop 1 = children.drop 1`, from those static facts,
the local guard and the ordered checked children. The same wrapper can run
INDUCT and FERTILIZE within one history.
[Level 11 integration and pending local cases](milawa-level11.md#pending-local-cases)

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.Level11.Tests +Silmaril.Logic.Milawa.Level11.Fertilize.Tests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/Fertilize/Tests.lean
```

Fixtures cover both orientations, a two-argument call, nested lambdas with
scoped actuals, a preserved tail, exact child and literal ordering, an invalid
appeal and a missing builder theorem. The audit prints the Lean axiom
dependencies of the validator, compiler and contracts.

| File under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `tactics/fertilize.lisp` | `c46f61fbf77435a924aac712c565722a861df73665b7531b15c5da716c12cbcd` |
| `logic/replace-subterm.lisp` | `6d0c8e03467da62f0e206379d4dc66a35c5d31fc199031b3f2d3b03cf5c8dfa3` |
| `build/replace-subterm.lisp` | `152de5624c0e125ade82d8a32f6d0a376497ad48015b1fcf552096972141aaad` |
| `build/lambda.lisp` | `a2bb04ac6b5998c18ca61ca176cb2b1b70cb57828813bd36aee96c05ca86cb6e` |
| `build/pequal.lisp` | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |
| `clauses/disjoined-update-clause-bldr.lisp` | `2e9067332d215107dafdfb1abb4065be0801bdd0cb3b7f0f2b95c7664c981de5` |

[guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/fertilize.lisp#L91-L124
[replace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/replace-subterm.lisp#L41-L83
[builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/fertilize.lisp#L298-L397
[hypothesis]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/fertilize.lisp#L197-L222
[pequal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L42-L190
[replace-proof]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/replace-subterm.lisp#L309-L355
[lambda]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/lambda.lisp#L783-L826
[update]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/disjoined-update-clause-bldr.lisp#L328-L346
[compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/fertilize.lisp#L402-L421
