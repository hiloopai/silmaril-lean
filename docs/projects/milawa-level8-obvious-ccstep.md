# Milawa Level 8 nonquoted obvious CCStep heads

`negativeNil_iff` characterizes the nonquoted branch of the pinned
`CLAUSE.OBVIOUS-TERMP` recognizer on typed terms. NOT and the negative IF
form take their first argument as the guts. EQUAL and IFF accept either
orientation of a quoted NIL operand. Both arguments must be quoted NIL
for the remaining operand to be NIL as well.
[Negative term recognizer][negative] · [Obvious predicate][obvious]

| Nonquoted RHS | Checked local recipe |
| --- | --- |
| `(NOT NIL)` | Instantiate `DEFINITION-OF-NOT`, evaluate `(IF NIL NIL T)` to T, and join the propositional equalities using `THEOREM-TRANSITIVITY-OF-PEQUAL`. The definition uses NOT/1 and the reduction uses IF/3. |
| `(IF NIL NIL T)` | Level 1 IF base evaluation proves equality with T at IF/3. |
| `(EQUAL NIL NIL)` | Level 1 EQUAL base evaluation proves equality with T at EQUAL/2. |
| `(IFF NIL NIL)` | An instance of `THEOREM-REFLEXIVITY-OF-IFF` proves equality with T at IFF/2. |

Each path applies `THEOREM-NOT-T-OR-NOT-NIL` to obtain the exact term
literal. The existing Level 1 witness uses base evaluation for the
closed IF and EQUAL subproofs where the source builder uses
`THEOREM-IF-REDUX-NIL` and EQUAL reflexivity. The NOT definition,
transitivity and final non-NIL conversion follow the source shape.
`NonquotedObvious.witness_accepted` proves acceptance of that specific
appeal in the caller's context from the term arity and the selected
facts. [Source builder][obvious-builder]

`CcStep.rewriteFacts` now supplies the selected obvious witness facts
when a rewrite RHS closes its head. `compileCcsteps_of_guard` then
applies to all four nonquoted heads under the same ordered-premise
contract. A closed head consumes zero residual slots. An open head's
residual occupies its first slot. The adapter splits these roles
before forced proof lookup and carries the same forced segment through
the compatible tail. `compileCcsteps_spec` gives exact conclusions for
the returned appeal and the supplied forest. The tests instantiate the
sufficiency theorem for each nonquoted head followed by an open rewrite.
They exercise last-occurrence deduplication, a separate open head with
an external residual, and rejection of reversed premise orders.
[CCStep head and goals][head] · [Closed builder][closed] · [Ordered checker][ordered]

Run the warning-strict fixture and theorem audit with

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level8.ObviousTerm.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level8/ObviousTerm/Tests.lean
```

ACL2 8.7 is pinned at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
SHA-256 digests are for files under `books/projects/milawa/ACL2`.

| File | SHA-256 |
| --- | --- |
| [`clauses/basic.lisp`][negative] | `48de9d928a56ba646ab05b0e314c4ea88d2dc2dbfa9744bb95e13588259e172b` |
| [`clauses/clean-clauses.lisp`][obvious-builder] | `b271c85672bf76529316e07b457a62b26ddce99e054cd53d6cfae369d5c237b1` |
| [`rewrite/ccsteps.lisp`][closed] | `37b0448054184950d940c490d8c825509db34b9c5b45da8940d8917fdc246e18` |
| [`rewrite/ccstep-check.lisp`][ordered] | `4b04263f6f496d5cdb3dd102e767ced03604c82e3aef07695439399607e9e680` |

[negative]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/basic.lisp#L108-L165
[obvious]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/clean-clauses.lisp#L497-L508
[obvious-builder]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/clean-clauses.lisp#L513-L555
[head]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L441-L515
[closed]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccsteps.lisp#L770-L804
[ordered]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/ccstep-check.lisp#L79-L106
