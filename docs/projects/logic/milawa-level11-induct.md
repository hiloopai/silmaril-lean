# Milawa Level 11 INDUCT

Import `Silmaril.Logic.Milawa.Level11.Induct.Thms` to check and compile an
INDUCT transition over the shared Level 1 checker. This is a typed source port
of ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`.
[Level 11 interfaces](milawa-level11.md) · [Level 1 checker](milawa-level1.md) ·
[Source](https://github.com/acl2/acl2/tree/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2) ·
[License](../../../NOTICES/milawa/LICENSE.md)

## Typed source validator

`Induct.Extras` represents the three decoded fields `(m, qs, all-sigmas)`.
The payload type supplies the tuple shape. `shapeOk` checks the syntax of the
measure, test list and substitution rows, the equality of the two list lengths,
and the existence of a nonempty first old clause. It compares the entire
current goal vector with the generated clauses followed by the old tail.
`Extras.envOk` checks the arities of the measure, the tests and every
substitution value, including unused bindings. `sourceStepOk` combines those
checks with the skeleton's goal syntax and arity checks. Empty case lists and
empty substitution rows are allowed. [INDUCT guards][guards] · [Skeleton guard][skeleton] ·
[Substitution maps][sigma]

The first old clause gives the exact right-associated formula `F`. Each test
term gives `qᵢ = ¬(testᵢ = 'NIL)`. The ordered generated prefix consists of
singleton term clauses.

| Position | Formula passed to `formulaTerm` |
| --- | --- |
| First | `Level1.basisStep F cases` |
| Second | `Level1.ordinalStep m` |
| One per case | `Level1.inductionStep F qᵢ rowᵢ` |
| One per substitution in case order | `Level1.measureStep m qᵢ σᵢⱼ` |

`formulaTerm` follows `logic.compile-formula`, using `EQUAL(a,b)`,
`IF(a,'NIL,'T)` and `IF(a,'T,b)` for equality, negation and disjunction.
`premises` and `childGoals` retain order and multiplicity. [Source formula encoding][formula] ·
[Level 1 projections][premises] · [Basis clauses][basis] · [Ordinal clauses][ordinal] ·
[Induction clauses][inductive] · [Measure clauses][measure]

## Checked lowering

`compileStep ctx extras old current children` takes the same context throughout.
It checks the source transition, the exact current goal conclusions, the
Level 1 input forest and the standalone `builderOk ctx` requirements. The
standalone entry needs the four fixed induction arities and uses the seven
primitive formulas in `formulaAxioms` to derive two bridge theorems.
For each generated child, it constructs the Level 1
proof of `Fᵢ ∨ (formulaTerm Fᵢ = 'NIL)` and resolves it with the child's
proof of `¬(formulaTerm Fᵢ = 'NIL)`. The resulting exact premise witnesses
form the children of a single Level 1 induction node. [Primitive formulas][axioms] ·
[Source conversion derivation][formula-proof] · [Source induction compiler][compiler]

`compileStep_complete` proves existence of a computed result under these
checks. `compileStep_checked` proves that the output forest checks with the
original ordered goals in the input context. `compileStep_induction` identifies
the induction node, its checked children and their exact ordered conclusions,
the suffix of original input appeals carried forward, and the resulting
`Level1.Derives` judgment. The Lean contracts start at typed data and already
lowered children. [Source partition and tail][partition]

## Skeleton dispatch and source wrapper

Import `Silmaril.Logic.Milawa.Level11.Wrapper.Thms` to check the typed
`LEVEL11.PROOFP` slice with a skeleton compiler as its core. The wrapper tag,
empty wrapper subproof list and three extras fields are represented by the
type. The core carries the worlds, the context carries the definition table,
and the wrapper checks that its claim equals the core claim. The context shape
check covers the declared arity-table and formula-list guards. Typed
name/Nat entries form the source arity map, with first-match lookup.
[Source wrapper][wrapper] · [Arity table][arity-table]

`Wrapper.staticOk_iff` exposes the ten fixed arities, global definition
syntax, arities and axiom membership, all world checks, and the source INDUCT
and FERTILIZE builder memberships, along with both conditional substitution
tactics. At the source pin, `@obligations` checks each registered
axiom in the axiom table and each registered theorem in the theorem table.
For `tactic.induct-compile`, these are the exact formulas in
`Induct.sourceAxioms` and `Induct.sourceTheorems`.

| Table | Source entries |
| --- | --- |
| Axioms | `axiom-reflexivity`, `axiom-equal-when-same`, `axiom-equal-when-diff`, `axiom-if-when-nil`, `axiom-if-when-not-nil` |
| Theorems | `theorem-commutativity-of-pequal`, `theorem-transitivity-of-pequal`, `theorem-if-when-same`, `theorem-not-t-or-not-nil` |

[Obligation expansion][obligations] · [Formula compiler obligations][formula-obligations] ·
[Equality builders][pequal] · [IF theorem][if-same] · [Definitions][definitions]

The wrapper supplies `Induct.FormulaEnvironment` from these static facts.
The compiler uses the checked transitivity and non-NIL theorems directly in
this path. The standalone compiler derives them with `axiom-equality` and
`axiom-t-not-nil` from its primitive set. `Tactic.induct` dispatches the
local guard and calls `compileStepWith` with the environment carried through
the backward history traversal. `Wrapper.compile_checked` and
`Wrapper.compile_derives` certify the selected root in the supplied context.
[Dispatch][dispatch] · [Source partition and tail][partition]

The static obligation lists project INDUCT, FERTILIZE and the two
conditional substitution tactics from the cumulative
`@obligations level11.step-okp`. The remaining registry entries come from
`tactic.compile-skeleton-step` for the other tactic builders, and from
`level10.step-okp` and its lower-level dependencies. A full wrapper also needs
the recursive `level11.proofp-aux` dispatcher for arbitrary Milawa core
appeals. This slice checks an already-lowered Level 1 child forest and the
supported skeleton history. [FERTILIZE obligations](milawa-level11-fertilize.md#skeleton-dispatch) ·
[Cumulative obligations and recursion][cumulative] ·
[Level 11 staging][staging]

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.Level1.Tests +Silmaril.Logic.Milawa.Level11.Tests +Silmaril.Logic.Milawa.Level11.Induct.Tests +Silmaril.Logic.Milawa.Level11.Fertilize.Tests +Silmaril.Logic.Milawa.Level11.ConditionalEqsubst.Tests +Silmaril.Logic.Milawa.Level11.Wrapper.Tests'
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/Induct/Tests.lean
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/Level11/Wrapper/Tests.lean
```

The fixture writes the child terms and expected Level 1 formulas independently
from the Lean generator. It includes a two-literal clause, uneven substitution
rows and an untouched tail. It checks rejected permutations, missing children,
wrong arities in unused bindings, malformed extras, a missing builder axiom,
an empty row and an empty case list. The axiom audit covers the guard,
premise vector, compiler and public contracts. The wrapper fixture executes
a world step and INDUCT after generalization. It uses the source theorem table
with neither extra standalone primitive in its axiom table. A second
wrapper fixture runs INDUCT and FERTILIZE in the same history, with
identical tail conclusions and distinct proof methods. The fixtures
reject missing obligations, mismatched wrapper claims, wrong fixed
arities and bad definition tables.

| File under `books/projects/milawa/ACL2` | SHA-256 |
| --- | --- |
| `tactics/induct.lisp` | `64db7648aef30a8beb3620895fc7c6d822cff033c6fa47a14631a55ffd1a2bfb` |
| `logic/proofp.lisp` | `2850a4ab8b65d8b6547c7d20e7bcf015d40e309184bf26b62b87e4b52972b6f6` |
| `logic/substitute-term.lisp` | `3476bff1324fb93a897379272549cefbfa1da9de7fa3aee5bb964c2e90a3035f` |
| `build/formula-compiler.lisp` | `14b9cd0fc65003d72b26ad23009ae567457f09f638b77637ba4fd171a530131c` |
| `build/axioms.lisp` | `346d8991d832c74e103f5746102caa410580c7d999afc9b39221424ebf4cd298` |
| `defderiv/context.lisp` | `c9550591ba1997b2d026c1f64b37363faf78860cd56bfa16a93154231722c919` |
| `build/pequal.lisp` | `20a421d59cfc8e6ce18adb5e0ae0e6fa1acf4603cd8a2fc45eeb8af1384dcbc2` |
| `build/if.lisp` | `950bdf9cfe11a367cba9240f3245f2f2838d51e5f99c3208a88cba0b43b5779f` |
| `levels/level11.lisp` | `25453e76f9a639a0682984d3d6efb8e30004c8cb380edf5ddc8eeb7f74fb238f` |
| `logic/terms.lisp` | `145434e59eb3abec1b3de18bbed8e73ae1e220eb4b26ed83791221f1d9c2705b` |
| `rewrite/definitions.lisp` | `c9d6557bce4af6f2526caf57a0553ff61bb0bb2ecd13437a02eb85b6f59db5f1` |

[guards]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/induct.lisp#L563-L609
[skeleton]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L696-L714
[sigma]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/substitute-term.lisp#L41-L107
[formula]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/formula-compiler.lisp#L66-L81
[premises]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/proofp.lisp#L885-L956
[basis]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/induct.lisp#L110-L158
[ordinal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/induct.lisp#L351-L382
[inductive]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/induct.lisp#L216-L276
[measure]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/induct.lisp#L432-L488
[axioms]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/axioms.lisp#L41-L67
[formula-proof]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/formula-compiler.lisp#L103-L212
[compiler]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/induct.lisp#L664-L703
[partition]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/induct.lisp#L793-L819
[staging]: https://github.com/hiloopai/silmaril-lean/pull/7039
[wrapper]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L273-L316
[arity-table]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/logic/terms.lisp#L1342-L1347
[obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/defderiv/context.lisp#L880-L931
[formula-obligations]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/formula-compiler.lisp#L199-L212
[pequal]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/pequal.lisp#L42-L286
[if-same]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/build/if.lisp#L45-L163
[definitions]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/rewrite/definitions.lisp#L54-L64
[dispatch]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/tactics/compiler.lisp#L403-L501
[cumulative]: https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/levels/level11.lisp#L41-L139
