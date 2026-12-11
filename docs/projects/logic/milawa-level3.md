# Milawa Level 3

Import `Silmaril.Logic.Milawa.Level3.Thms` for typed checking and checked
Level 1 witnesses. Level 3 uses the shared `Formula` and `Context` and a
typed appeal tree. Method names use `Level1.Method.ofName`. Use
`Level3.Extras.inherited` for predecessor extras, `.formulas` for
multi-associative expansion, and `.subset` for generic subset. The two
formula-list forms preserve order and duplicates. [Level 2](milawa-level2.md)

## Checking and derivability

- `Level3.step` checks the method, claim, ordered child conclusions, and
  extras in the supplied context. `step_iff_source` gives the corresponding
  typed source contract. The 52 fixed guards match one common substitution
  for term and formula metavariables and check the supplied inputs and
  side predicates. The four handwritten guards check the exact list and
  prefix contracts. The remaining tags use the exported Level 2 step.
- `Level3.level.check` first calls `checkContext`, then checks each node
  and every child with the active Level 3 checker. `checkContext_iff`
  identifies the wrapper's five axiom and nineteen theorem memberships
  and the first-match arities `NOT/1`, `EQUAL/2`, `IFF/2`, and `IF/3`.
  The membership checks use the exact formulas in their own tables.
  `accepts_iff_source` gives the full typed wrapper and tree contract.
- `Level3.step_derives` derives the claim from the wrapper's
  `SourceContext` facts and derivations of the immediate child conclusions
  in that context. This is the predecessor interface for higher-level
  dispatch. A higher level delegates the local step and checks the
  children at its own level.
- `Level3.checked_witness` gives an accepted Level 1 appeal with the
  identical claim and context for every accepted Level 3 appeal.
  `Level3.check_sound` gives validity in any interpretation satisfying
  `Level1.Compatible` and `Context.Satisfies`. The checker uses the
  recognizers and context tables directly. Kernel-checked proof
  derivations establish the witness theorem independently.

The fixed derivations include two helper-only builders. The public
dispatcher includes all 56 source tags in order. The handwritten witnesses
use ordered modus ponens, disjunction inclusion and the Level 2
propositional rules. The context gate applies to every call of the
standalone wrapper, including appeals containing only predecessor steps.
Serialized Lisp decoding, event admission, and evaluator correspondence
for historically admitted code remain outside the typed contract.
[Dispatcher and obligations][dispatch] · [Standalone wrapper][wrapper]

## Source pins

The reference is ACL2 8.7 at commit
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The wrapper expands
`@obligations level3.step-okp` into structural memberships of the inherited
axiom and theorem formulas. The generated recognizers check the `:from`
arity conditions and `:where` predicates. [Obligation expansion][obligations] ·
[Recognizer generator][recognizer]

| Book under `books/projects/milawa` | SHA-256 |
| --- | --- |
| `ACL2/levels/level3.lisp` | `1674b1f8e708b763a506c29ae9d2d22c165fdfb2b6083addca0aa6e278a0d865` |
| `ACL2/build/axioms.lisp` | `346d8991d832c74e103f5746102caa410580c7d999afc9b39221424ebf4cd298` |
| `ACL2/build/pequal.lisp` | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |
| `ACL2/build/equal.lisp` | `8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1` |
| `ACL2/build/iff.lisp` | `53f9f2fb744ec904b9c59c51a28181646025cf59602aba0b8a5514827bc307c2` |
| `ACL2/build/if.lisp` | `950bdf9cfe11a367cba9240f3245f2f2838d51e5f99c3208a88cba0b43b5779f` |
| `ACL2/build/not.lisp` | `d14b17aea15aab366b76f7aa5a490a068d8cac77909e48b4626e471e324d300e` |
| `ACL2/clauses/disjoined-update-clause-bldr.lisp` | `2e9067332d215107dafdfb1abb4065be0801bdd0cb3b7f0f2b95c7664c981de5` |
| `ACL2/build/prop-list.lisp` | `c6fdfb57102e1fffe05c15160e423a22d46f7e2ffd0a6eb89f1cec6bc2cdec56` |
| `ACL2/build/disjoined-subset.lisp` | `84829b3321db2de6e359d4f090600ef36800ff962b99d02bcfbf3d75cbd42b56` |

## Checks

```sh
lake build --wfail +Silmaril.Logic.Milawa.Level3.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level3/Tests.lean
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level3.Tests'
```

[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level3.lisp#L371-L381
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level3.lisp#L47-L191
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L910-L933
[recognizer]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/defderiv.lisp#L437-L451
