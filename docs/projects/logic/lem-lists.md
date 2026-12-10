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
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Library.Lists.Tests +Silmaril.Logic.Lem.Library.Lists.Thms'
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
