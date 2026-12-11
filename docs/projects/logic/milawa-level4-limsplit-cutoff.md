# Milawa Level 4 limited-split cutoff

Import `Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Thms` for the typed local
rule and its construction of a checked [Level 1 appeal](milawa-level1.md).

## Pinned source

The reference is ACL2 **8.7**, commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The Level 4 dispatcher calls
`clause.limsplit-cutoff-bldr-nice-okp` with the appeal alone. The surrounding
Level 4 proof check traverses every child. [Dispatcher][level4] · [Proof traversal][traversal]

| File under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| [`levels/level4.lisp`][level4] | `09ccceeeb997eab7bbcacce0607d0e93664ca838a8a82cac9ad5a0f79f1d124b` |
| [`clauses/aux-limsplit-bldr.lisp`][builder] | `978d8fa6326d076ca0b6e8c8f70b4c1d599126f9bee2bb89c727f7672e769649` |
| [`clauses/aux-split.lisp`][goal] | `7e19ab5b8b525498db023fdd0dea5a262c51a0396ea882b7f721b83e0be2eeb0` |
| [`clauses/basic.lisp`][clause] | `48de9d928a56ba646ab05b0e314c4ea88d2dc2dbfa9744bb95e13588259e172b` |
| [`logic/term-formula.lisp`][literal] | `3b5b222bb60681a6505204b752c2f83a362a5e599d57a41e4b8eba39c1476b70` |
| [`clauses/prop.lisp`][rotation] | `4ca7e5decd893965ce5861be95770c5e20fef37505439ba76ecc9cb617751d37` |
| [`build/prop.lisp`][prop] | `5a703171d86298ca3d30129d4c9c13fcfcb1b30e4818738d3b7b6e147513cbd4` |
| [`build/disjoined-subset.lisp`][reverse] | `84829b3321db2de6e359d4f090600ef36800ff962b99d02bcfbf3d75cbd42b56` |

## Typed guard

Let `C(ts)` be the right-associated disjunction of the literals
`¬(t = 'NIL)` in list order. The singleton clause is its literal. The empty
clause has no formula. On input in the typed appeal domain, the guard requires
all of the following. [Clause encoding][clause] · [literal encoding][literal] · [guard][guard]

- The exact method symbol `CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE`, a proper
  two-element extras tuple `(todo done)`, and exactly one child.
- Every term in both cons spines passes the syntax recognizer. The `todo`
  spine ends in NIL. The final atom of `done` is immaterial. At least one
  spine is nonempty.
- The child conclusion is syntactically equal to `C(reverse done ++ todo)`.
- The claim is syntactically equal to `C(todo) ∨ C(done)` when both lists
  are nonempty. When just one is nonempty, the claim is its clause formula.

`Input` projects an already structurally recognized appeal to its method,
claim, immediate child conclusions and extras. `none` represents a malformed
outer extras tuple. `todoProper` retains the only final-atom test. A dotted
`done` and a proper `done` with the same spine have the same image.
The equations and term syntax tests ensure that the claim and the immediate
child conclusion have formula syntax. The typed interface uses the object,
term, and formula domain of [Level 1](milawa-level1.md). The source
`-nice-high` constructor writes the child formula into the claim field.
The local checker compares that field with `clause.aux-split-goal`, so
such an appeal passes only when those two formulas coincide and the other
guards hold. [Appeal recognizer][appeal] · [Term recognizer][terms] · [Guard and high constructor][guard]

`sourceOk_iff` proves that the Boolean guard accepts exactly the inputs
satisfying `SourceGuard`. The guard has no context parameter. In particular,
it can accept a term whose function has no arity entry. The proof obligations
on the child come from the surrounding checker.

## Level 1 construction

`derives` proves that every accepted typed step with a Level 1 derivation
of its child conclusion has a Level 1 derivation of its exact claim in the
same context. `build` constructs a checked Level 1 appeal from the two
formula equations and a checked Level 1 child. Its result carries the
exact claim and a proof of successful checking. It handles all three
nonempty cases. [Source builder and its conclusion theorem][builder]

| Input spines | Construction |
| --- | --- |
| Only `todo` | Reuse the child. |
| Only `done` | Reverse the child disjunction, using identity for a singleton. |
| Both | Commute the first literal of reversed `done` to the right, then move each remaining literal of reversed `done` to the front of that right operand. The left operand ends as the entire `todo` disjunction. |

The local rotation uses the source's propositional compositions. The
construction emits only Level 1 propositional schema, cut, associativity,
expansion, and contraction nodes above the supplied child. It needs no
Level 2 or Level 3 helper interface, extra axioms, or new context entries.
The reverse branch follows the source's recursive reversal rather than its
export alias for generic subset. [Rotation][rotation] · [Propositional helpers][prop] · [Reversal and export alias][reverse]

The source correspondence is a transcription at the typed boundary. Raw
Lisp decoding, a mechanized equivalence to the Lisp implementation, a
recursive Level 4 dispatcher, and its integration gates are outside this
module. An integrated dispatcher must supply the Level 1 derivation of the
single child, regardless of which method accepted that child.

## Checks

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level4/LimsplitCutoff/Tests.lean
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Tests'
```

The test module covers exact formula association and order, duplicate
literals, each builder branch, malformed guards, and acceptance that is local
to the parent. It rechecks constructed appeals and prints the kernel axiom
dependencies.

[level4]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L47-L113
[traversal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L198-L228
[builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-limsplit-bldr.lisp#L45-L246
[goal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-split.lisp#L169-L181
[clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp#L43-L66
[literal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/term-formula.lisp#L40-L77
[rotation]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/prop.lisp#L50-L60
[prop]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/prop.lisp#L42-L222
[reverse]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/disjoined-subset.lisp#L422-L558
[guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/aux-limsplit-bldr.lisp#L253-L284
[appeal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L67-L112
[terms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L326-L416
