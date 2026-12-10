# Lem list libraries

The [pinned library][lib] supplies ordinary definitions for every represented
function in List, List_extra and Sorting except List.(::). The
[constructor import][cons] already covers that specification. Its two
printer declarations use the same scheme. No other value or type is
installed by [Library.Lists.adapter][adapter].

## Composition

Combine the adapter for the selected target and existing type model before
the general directive handler. Keep the ordinary expression, recursion,
class, pattern, sugar and scalar policies. The [site table][sites] uses
canonical keys, including `List.++` for the ASCII spelling `append`.
It checks the whole lowered scheme, including the leading Eq dictionary
where required. The checker requires the lexical owner, the selected
target, the source formals and the actual backend expression. Theory
imports keep their order and scope. The two Isabelle Sorting imports are
separate jobs.

Only metadata is published. In particular, the hook cannot define a missing
value, change the runtime or install an expansion. [Records.repAt][thms]
recovers the resolved symbol after any checked extension and proves equality
of its interpretations at every type assignment. A matching text and type
do not prove that a source definition agrees with a backend constant.
Retain these jobs as foreign obligations. A named import of a theory does
not establish its contents.

## Reproduction

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Lists.Tests +Silmaril.Logic.Lem.Library.Lists.Thms +Silmaril.Logic.Lem.Library.Lists.Fold.Tests +Silmaril.Logic.Lem.Library.Lists.Extra.Tests'
```

The [tests][tests] link recursive library excerpts and a client with both
selections. To audit unmodified source bytes, pass each file's contents and
capitalized module name to `Library.Lists.Tests.inventory`. It parses the
file and compares all selected function printers with their preceding
specifications and aliases. This inventory uses the pinned Eq dictionary
and Maybe head. It does not elaborate the whole dependency closure.

| Source | HOL4 | Isabelle | SHA-256 |
|---|---:|---:|---|
| list.lem | 25 | 29 | `93ef11dbc89df5fb7fec9e598b743b93691179a5c5548c7d6e70fafa758fc04e` |
| list_extra.lem | 6 | 5 | `61fbad1433d392428692643d5002a1b3ac01142fc2ab7392aa156eebf75cecbe` |
| sorting.lem | 3 | 5 | `4a2ffdd0d80444f41aac0e6bc6c5c4c663cbbed912cbade4c4fbcca24230ef98` |

[lib]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library
[sites]: ../../../Silmaril/Logic/Lem/Library/Lists/Sites.lean
[adapter]: ../../../Silmaril/Logic/Lem/Library/Lists/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Library/Lists/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/Library/Lists/Tests.lean
[cons]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Import.lean

## Compiled folds

[Fold.certify][certify] compares the focus and the closed base and step
of the existing curried list compiler with typed lambda terms. It checks
the argument order and the use of the recursive answer. The raw source
spelling is immaterial here. [Matches.body][fold] proves pointwise equality
of the compiled definition with the indicated fold at any type assignment,
provided the data and list fragments have their standard meanings.
`Matches.after` follows the symbol through a continuation.
`Matches.targets_iff` characterizes exactly which fresh interpretations
satisfy the translated equations. It uses the original recursive arms,
standard list constructors and the repository's target model comparison.

The [regression][foldtests] obtains the actual compiled steps from ordinary
Lem syntax. Pass the original file text to `Fold.Tests.inspectFold` to
repeat the check on its two closed fold definitions. These are executable
source checks with a proof-producing checker. The mathematical results
apply to the typed certificate, independent of the parser. The HOL4
FOLDR order is `f b l`. [Isabelle][ilist] takes `f l b`. The inventory
checks precisely that permutation.

## Partial list operations

[Extra][extra] models the source equations with a parameter for the result
of each call to failwith. Head, tail, last and init agree with the usual
list operations on nonempty lists. Nth agrees with indexing below the
length and with [HOL4 EL][hol] applied index first. The proof for EL uses
only the nonempty equation of HD. Distinct choices on an invalid input
can give different observations.

For unequal lengths, zipSameLength returns the paired prefix followed by
the failure result. HOL4 ZIP takes a pair and its [pinned definition][zip]
truncates. Agreement is equivalent to equal lengths or an empty failure
result. The [scalar prover profile][scalar] chooses the distinguished point
of the result type. This is the empty list at list result types, giving
total agreement also for TL and FRONT. This conclusion does not apply to
an exception-raising implementation. It does not fix HD or LAST on an
empty list in a foreign model. The [head and tail regression][extraTests]
links the original pattern bodies and the scalar import on both targets.

[certify]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Defs.lean
[fold]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Thms.lean
[foldtests]: ../../../Silmaril/Logic/Lem/Library/Lists/Fold/Tests.lean
[extra]: ../../../Silmaril/Logic/Lem/Library/Lists/Extra/Thms.lean
[extraTests]: ../../../Silmaril/Logic/Lem/Library/Lists/Extra/Tests.lean
[scalar]: ../../../Silmaril/Logic/Lem/Library/Scalar/Defs.lean
[hol]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/listScript.sml
[zip]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/list/src/listScript.sml#L1790-L1818
[ilist]: https://isabelle.in.tum.de/dist/library/HOL/HOL/List.html
