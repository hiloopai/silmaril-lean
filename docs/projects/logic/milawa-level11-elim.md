# Milawa Level 11 destructor elimination

Import `Silmaril.Logic.Milawa.Level11.Elim.Thms` for the typed guards and
checked backward compilers for `ELIM-FIRST` and `ELIM-ALL`. The source
is ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Level 11 contracts](milawa-level11.md) · [License](../../../NOTICES/milawa/LICENSE.md)

## Selection and ordered goals

The tag selects FIRST or ALL. The extras are the ordered `elim.namesp`
alist of variable keys and proper variable lists. Map lookup takes the
first entry, including when that entry has too few usable names. The
collector scans ordinary calls left to right for unary `CAR` or `CDR`
calls of a variable and skips applied lambdas. The greatest occurrence
count wins, with ties keeping the first occurrence. When no such
occurrence exists, the first top-level `NOT` of a `CONSP` call whose
first argument is a variable supplies the backup. [Collector][collector] ·
[Counting and backup][selector]

The compiler subtracts the old clause's free variables from the first
preferred list and keeps the last occurrence of each remaining name.
It takes the first two results. When this attempt fails it tries the
first `UNPREFERRED` entry with the same freshness test. The free-variable
collector visits lambda actuals and leaves bodies in their own scope.
`selection_valid` checks that both chosen names are valid variables,
fresh for the old clause and distinct. [Fresh names][names] ·
[Free variables][vars] · [Last-occurrence deduplication][dedup]

For an old clause `G`, let `B(G)` be its ordered block. When selection
fails, `B(G)` is the singleton `[G]`. A successful selection of
`x, a, d` gives the following two clauses in order.

1. `CONSP(x) :: G`
2. `G[x ← CONS(a,d)]`

| Tag | Guard and builder selection | Tactic runner |
| --- | --- | --- |
| `ELIM-FIRST` | Requires an old head `G` and exact current goals `B(G) ++ oldTail`. The compiler consumes the first `B(G).length` appeals and returns the old head proof followed by the actual input suffix. | Extends any nonempty old vector satisfying the source input types. The singleton block allows a no-op. |
| `ELIM-ALL` | Requires the concatenation of the blocks in old vector order. The compiler consumes one or two appeals per old clause in the same order and returns one appeal per old clause. The empty vector and unchanged vectors are valid. | Extends only when the vector length changes. |

`source_layout` states the exact current goals on acceptance. The number
passed to the source block function by the list wrapper changes only its
diagnostic output. The Level 11 skeleton guard separately checks the
nonempty clauses and their arities. [Clause generator and builder][clause] ·
[List generator and builder][list] · [FIRST][first] · [ALL][all]

## Wrapper and checked construction

The live `TACTIC.WORLD` aggregate comprises the rewrite options, theory
table, definitions, all-rules list and assumption controls. ELIM's
skeleton guard and builder dispatch pass only the skeleton and its
appeals. The name map comes from the recorded extras. The wrapper
continues to validate its world table and supplies `CAR/1`, `CDR/1`,
`CONSP/1` and `CONS/2` from its fixed arity profile.
[World aggregate][world] · [Guard and compiler dispatch][dispatch] ·
[Level 11 static checks][wrapper]

Both ELIM tags use these exact transitive source memberships.

| Table | Entries |
| --- | --- |
| Axioms | `axiom-cons-of-car-and-cdr`, `axiom-reflexivity` |
| Theorems | `theorem-commutativity-of-pequal`, `theorem-transitivity-of-pequal`, `theorem-substitute-into-not-pequal`, `theorem-reflexivity-of-equal`, `theorem-symmetry-of-equal` |

The pinned obligations declaration names `build.disjoined-commute-equal`
and contributes the two object-level EQUAL theorems. The executed
builder calls `build.disjoined-commute-pequal`; its commutativity
theorem is already in the conditional replacement closure. The typed
wrapper preserves the declared inventory. The checked witness uses the
meta-equality commutativity entry directly. [Destructor axiom][axiom] ·
[Declared obligations and call][clause] · [Object equality builder][equal] ·
[Meta-equality builder][pequal]

For a two-clause block the compiler swaps the equality in the destructor
axiom and instantiates it at `x`, obtaining
`CONSP(x) = NIL ∨ x = CONS(CAR(x),CDR(x))`. The first appeal supplies
`¬(CONSP(x) = NIL) ∨ G`. The second is instantiated simultaneously
with `a ← CAR(x)` and `d ← CDR(x)`. Freshness and lambda scoping
prove that its instantiated conclusion is exactly
`G[x ← CONS(CAR(x),CDR(x))]`. Checked FERTILIZE replacement transport,
using the shared equality facts, gives `CONSP(x) = NIL ∨ G`. Cut and
contraction return `G`. For singleton blocks the builder returns the
first input appeal directly. [Pinned conditional replacement builder][conditional] ·
[Shared replacement transport](milawa-level11-fertilize.md)

`Elim.compileStepWith_complete` proves that an accepted local guard,
the exact builder environment and an ordered checked input vector
suffice. `Elim.compileStepWith_checked` certifies the exact old vector,
checked appeals in the input context and the FIRST appeal suffix.
`Elim.compileStepWith_derives` proves same-context Level 1 derivability.

## Skeleton dispatch

`Tactic.elim` carries the decoded variant and name map.
`Wrapper.elim_complete` projects the exact static obligations, certifies
the ordered same-context result for each variant and preserves FIRST's
actual appeal suffix. The wrapper fixture runs both tags in one history
and checks rejection when the destructor axiom or declared EQUAL
symmetry entry is missing. [Pending cases](milawa-level11.md#pending-local-cases)

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.World.Tests +Silmaril.Logic.Milawa.Level11.Tests +Silmaril.Logic.Milawa.Level11.Induct.Tests +Silmaril.Logic.Milawa.Level11.Fertilize.Tests +Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Tests +Silmaril.Logic.Milawa.Level11.Elim.Tests +Silmaril.Logic.Milawa.Level11.Wrapper.Tests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/Elim/Tests.lean
```

The fixtures cover source-first ties, backup selection, first alist
lookup, last-occurrence deduplication, unavailable names, scoped lambda
replacement and instantiation, two active ALL blocks separated by a
pass-through clause, and ordered FIRST tail appeals with repeated
conclusions. They also cover empty ALL, no-progress records, wrong
ordering, and invalid child appeals.

| File under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `tactics/elim.lisp` | `e28da7e2dfff7507454237de4b445cf0711d081c4a5a71b78bcc6cc9de8c8fd1` |
| `tactics/worldp.lisp` | `35365551ce5e4e72e1550f8f161dde5e59b3c8eccec0276e70898bb09f6301bd` |
| `tactics/compiler.lisp` | `6adf6485ef176ce5c310d8b890797a45245a131242ec81654309257d0bf60a15` |
| `tactics/conditional-eqsubst.lisp` | `0cb7468e042573e71879aa1467751ec88373a1389479c58109be4aa77cfdd88f` |
| `build/axioms.lisp` | `346d8991d832c74e103f5746102caa410580c7d999afc9b39221424ebf4cd298` |
| `build/equal.lisp` | `8009982121032834be228294e6b21e6022b24dbe7a7445aa1310799dd422aee1` |
| `build/pequal.lisp` | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |
| `logic/terms.lisp` | `145434e59eb3abec1b3de18bbed8e73ae1e220eb4b26ed83791221f1d9c2705b` |
| `utilities/utilities.lisp` | `725b7c853fa333b3e9696a09d6cf003e96c1d8aef1abe352077379ac47f1e3cb` |
| `levels/level11.lisp` | `25453e76f9a639a0682984d3d6efb8e30004c8cb380edf5ddc8eeb7f74fb238f` |

[collector]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/elim.lisp#L213-L259
[selector]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/elim.lisp#L425-L502
[names]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/elim.lisp#L549-L581
[vars]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L218-L256
[dedup]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/utilities/utilities.lisp#L1606-L1619
[clause]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/elim.lisp#L640-L805
[list]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/elim.lisp#L812-L932
[first]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/elim.lisp#L939-L1065
[all]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/elim.lisp#L1077-L1187
[world]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/worldp.lisp#L46-L85
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L293-L506
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L272-L316
[axiom]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/axioms.lisp#L92-L95
[equal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/equal.lisp#L212-L232
[pequal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L56-L89
[conditional]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/conditional-eqsubst.lisp#L271-L298
