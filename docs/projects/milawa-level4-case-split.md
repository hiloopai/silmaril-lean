# Milawa Level 4 case-splitting rules

Import `Silmaril.Logic.Milawa.Level4.CaseSplit.Thms` for the two typed local
rules and their contextual Level 1 witness theorems. The source is ACL2
**8.7**, commit `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Level 4 dispatcher][dispatcher]

| Source file under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| [`clauses/if-lifting/casesplit-bldr.lisp`][rules] | `b63dc1632b768e74cf7d53ae207fd7b1a1ea263c431a61399595408857b38cd8` |
| [`defderiv/defderiv.lisp`][generator] | `90029284e66fdd3bcb8844e4d046fe584b83a4e5010f6b13a27fdc8f0794442c` |
| [`levels/level4.lisp`][wrapper] | `09ccceeeb997eab7bbcacce0607d0e93664ca838a8a82cac9ad5a0f79f1d124b` |

For test term `x`, result term `a`, and branch terms `y` and `z`, write
`T = (x = 'NIL) ∨ (a = y)`, `E = ¬(x = 'NIL) ∨ (a = z)` and
`R = (a = IF(x, y, z))`. The equalities in these formulas are
`PEQUAL*`. The exact ordered patterns are as follows. [Rule declarations][rules]

| Method | Claim | Child conclusions in order |
| --- | --- | --- |
| `CLAUSE.CASES-LEMMA1-BLDR` | `R` | `T`, `E` |
| `CLAUSE.DISJOINED-CASES-LEMMA1-BLDR` | `P ∨ R` | `P ∨ T`, `P ∨ E` |

Both guards require NIL extras. The generated recognizers check term or
formula arities for separately supplied `:from` entries. These two rules
have only proof entries, so their guards make no arity-table queries.
`sourceOk_iff` identifies the Boolean checker with the transcribed patterns
on the typed appeal view, assuming the surrounding checker has recognized
the appeal's syntax. [Guard generator][generator] · [Arity checks][arity]

`Obligations` specifies the part of the source wrapper needed by these
builders. The first lookup for `IF` must return arity three and the exact
`clause.cases-lemma` formula, `¬T ∨ (¬E ∨ R)` on the source variables
`X`, `A`, `Y`, `Z`, must be in the theorem table. The proof instantiates
that theorem in the same context and applies it twice to the checked child
conclusions. In the disjoined rule, both applications preserve the common
left operand. `derives` proves contextual Level 1 derivability under these
obligations and `witness` supplies existence of an accepted Level 1 appeal.
`derives_from_wrapper` obtains both facts directly from `Wrapper.check` in
the [typed context gate](milawa-level4.md). The local guard equivalence
continues to apply independently of this gate. [Source theorem][theorem] · [Wrapper][wrapper]

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level4.CaseSplit.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level4/CaseSplit/Tests.lean
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level4.CaseSplit.Tests'
```

[dispatcher]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L74-L76
[theorem]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/casesplit-bldr.lisp#L79-L112
[rules]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/casesplit-bldr.lisp#L114-L151
[arity]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L322-L338
[generator]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L436-L451
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level4.lisp#L337-L347
