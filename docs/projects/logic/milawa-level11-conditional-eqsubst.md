# Milawa Level 11 conditional equality substitution

Import `Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Thms` for the typed
guards and checked backward compilers for `CONDITIONAL-EQSUBST` and
`CONDITIONAL-EQSUBST-ALL`. The source pin is ACL2 8.7 at
`bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Level 11 contracts](milawa-level11.md) · [License](../../../NOTICES/milawa/LICENSE.md)

## Typed source guard and selections

The decoded extras are the hypothesis term `h`, left-hand term `a` and
right-hand term `b`. Let `C = [NOT(h), EQUAL(a,b)]` and let `R(G)`
replace `a` by `b` throughout the clause `G`. Replacement selects a whole
term match before its children, keeps installed copies of `b` as given,
and traverses lambda actuals with the body in its own scope. The local
guard checks all three terms, their context arities, the surrounding goal
shape and arities, and exact equality of the source's ordered goal vector.
It permits a replacement with no effect. [First guard][first-guard] ·
[All guard][all-guard] · [Replacement traversal][replace]

| Tactic | Previous goals | Current goals and source selection |
| --- | --- | --- |
| `CONDITIONAL-EQSUBST` | First clause `G` followed by a tail | `C`, `h :: G`, `R(G)`, then the identical tail. The compiler uses the first three appeals in those positions and returns the old first proof followed by the exact remaining input appeals. |
| `CONDITIONAL-EQSUBST-ALL` | `G₁ … Gₙ` | `C`, then `h :: G₁ … h :: Gₙ`, then `R(G₁) … R(Gₙ)`. The compiler takes the first appeal, splits the rest at `n`, and pairs the two blocks in order. An empty old vector still has exactly the correctness child and lowers to the empty vector. |

`source_layout` states exact current goals on guard success.
`SourceSelection` describes the first correctness appeal and the exact
input slices selected by each compiler. `compileStepWith_checked` proves
that the output conclusions are the old vector, all appeals check in the
input context, and the single-clause variant satisfies
`prior.drop 1 = children.drop 3`. [First compiler][first-build] ·
[All compiler][all-build]

## Builder facts and checked lowering

Both source builders inherit the same exact memberships, partitioned below.
The source wrapper supplies the `EQUAL/2` and `NOT/1` arities. The typed
local environment predicate checks only the three extras. [First obligations][first-build] ·
[All obligations][all-build] · [Source obligation expansion][obligations]

| Table | Source entries |
| --- | --- |
| Axioms | `axiom-reflexivity`, `axiom-equal-when-diff` |
| Theorems | `theorem-commutativity-of-pequal`, `theorem-transitivity-of-pequal`, `theorem-substitute-into-not-pequal`, `theorem-equal-nil-or-t`, `theorem-not-t-or-not-nil`, `theorem-not-when-not-nil` |

The first child proves the clause-wise disjunction
`NOT(h) ≠ NIL ∨ EQUAL(a,b) ≠ NIL`. The pinned lemma converts it to
`h = NIL ∨ a = b` using the EQUAL and NOT entries above. This is the
premise for the checked FERTILIZE congruence and literal transport
under the common disjunct `h = NIL`. Only their shared reflexivity,
commutativity, transitivity and negative equality substitution facts are
consumed. The FERTILIZE equality-hypothesis selector has no role here.

Each replacement proof transports to `h = NIL ∨ G`. Its corresponding
applicability proof supplies `¬(h = NIL) ∨ G`. Cut and contraction return
`G`. The ALL compiler supplies the same first correctness witness to
every pair of appeals. `compileStepWith_complete` proves that the
local source guard, exact builder facts and ordered checked child
appeals suffice. `compileStepWith_derives` gives same-context
`Level1.Derives` for every returned conclusion.
[Correctness lemma and builder][lemma] · [EQUAL rules][equal] ·
[NOT rule][not] · [Clause transport][update] · [Shared congruence](milawa-level11-fertilize.md)

## Skeleton dispatch

`Tactic.conditionalEqsubst` represents the two exported tags with their
`Variant`. The history compiler uses the conditional substitution
environment from `Wrapper.environment`. The exact inherited table
memberships and fixed arities are the projection of `Wrapper.staticOk_iff`.
`Wrapper.conditionalEqsubst_complete` certifies the dispatcher for both
tags, including `SourceSelection` and the untouched tail in the
first-clause case. The wrapper fixture runs both tags in one history.
[Pending local cases](milawa-level11.md#pending-local-cases)

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.World.Tests +Silmaril.Logic.Milawa.Level11.Tests +Silmaril.Logic.Milawa.Level11.Induct.Tests +Silmaril.Logic.Milawa.Level11.Fertilize.Tests +Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Tests +Silmaril.Logic.Milawa.Level11.Wrapper.Tests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/ConditionalEqsubst/Tests.lean
```

Fixtures spell out both source layouts, include a scoped lambda actual
and an installed RHS containing the original target, and cover empty ALL,
permuted blocks, invalid appeals and a missing obligation. Repeated
conclusions carry distinct proof methods so the tests can observe
positional selection.

| File under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `tactics/conditional-eqsubst.lisp` | `0cb7468e042573e71879aa1467751ec88373a1389479c58109be4aa77cfdd88f` |
| `tactics/conditional-eqsubst-all.lisp` | `a43e0e7063a55c41a4cfef239525fd40ae9a28f47b0108a5dc6bd581b645fd18` |
| `build/equal.lisp` | `8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1` |
| `build/not.lisp` | `d14b17aea15aab366b76f7aa5a490a068d8cac77909e48b4626e471e324d300e` |
| `logic/replace-subterm.lisp` | `6d0c8e03467da62f0e206379d4dc66a35c5d31fc199031b3f2d3b03cf5c8dfa3` |
| `build/replace-subterm.lisp` | `152de5624c0e125ade82d8a32f6d0a376497ad48015b1fcf552096972141aaad` |
| `clauses/disjoined-update-clause-bldr.lisp` | `2e9067332d215107dafdfb1abb4065be0801bdd0cb3b7f0f2b95c7664c981de5` |

[first-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/conditional-eqsubst.lisp#L129-L167
[all-guard]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/conditional-eqsubst-all.lisp#L41-L74
[replace]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/replace-subterm.lisp#L41-L83
[first-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/conditional-eqsubst.lisp#L363-L386
[all-build]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/conditional-eqsubst-all.lisp#L252-L276
[lemma]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/conditional-eqsubst.lisp#L257-L299
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L880-L931
[equal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp#L63-L88
[not]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/not.lisp#L98-L142
[update]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/disjoined-update-clause-bldr.lisp#L328-L346
