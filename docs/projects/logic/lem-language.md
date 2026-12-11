# Typing Lem source before choosing a model

## Open operands

Import [Language.Scopes](../../../Silmaril/Logic/Lem/Reconstruction/Language/Scopes.lean).
For an original expression `e`, the proposition `c.Judges g ns e.val`
takes a [demand and store](../../../Silmaril/Logic/Lem/Reconstruction/Language/Common.lean)
and a lexical namespace. A demand specifies the type parameters, local
names and types, result type, size assignment and permission to use
declared backend tokens. A store holds schemes at canonical keys, class
and family registrations, and typed quotation grants. It contains no
values. A name in the store is usable only through lexical resolution.

`Demand.judges_iff` reconstructs a `Demand.Term` with the same syntax
and type. Its tree retains explicit instances and ordered, open
subtrees. `Demand.Judges.typed` forgets the
[variable guards](../../../Silmaril/Logic/Lem/Reconstruction/Language/Scope.lean)
to recover the existing expression judgment. The guards distinguish
a simple binder from a visible nullary constructor. Representation
formals and ordinary patterns have different scope rules.

The [fixed sum of rules](../../../Silmaril/Logic/Lem/Reconstruction/Language/Terms.lean)
is available recursively in every child. For example, the
[comprehension test](../../../Silmaril/Logic/Lem/Reconstruction/Language/ScopeTests.lean)
uses an outer list called `x` as the domain of a Boolean binder also
called `x`. Its result keeps both matching occurrences in order.

| Rules | Direct meaning and bridge |
| --- | --- |
| [Patterns](../../../Silmaril/Logic/Lem/Reconstruction/Language/Pattern.lean) | [Matching and first-row selection](../../../Silmaril/Logic/Lem/Reconstruction/Language/PatternThms.lean) agree with the existing pattern compiler when its tests and projections implement the given observations. Refutable patterns can be typed before a hit is known. |
| [Scalar and vector operations, records, binders](../../../Silmaril/Logic/Lem/Reconstruction/Language/Extras/Defs.lean) | [Operations and open continuations](../../../Silmaril/Logic/Lem/Reconstruction/Language/Extras/Thms.lean) use designated carriers, record laws, the selected bind and the domains actually traversed. |
| [Qualified references](../../../Silmaril/Logic/Lem/Reconstruction/Language/Qualified/Calls.lean) | [Dictionary application](../../../Silmaril/Logic/Lem/Reconstruction/Language/Qualified/Thms.lean) keeps registration order and actual size assignments. It does not infer algebraic laws from a method's type. |

## Interpreting a chosen tree

`Demand.denote` takes a value assignment for the two channels of named
symbols and interpretations of primitive observations. It can be used
as a shallow Lean function without emitting a term. To interpret the
same syntax after linking, supply `Symbols` for the lexical store.
[Store.supplies](../../../Silmaril/Logic/Lem/Reconstruction/Language/Transport.lean)
gives a unique ordinary symbol map whenever the destination supplies
the schemes. `Symbols.after` preserves both channels along an extension.
`Demand.preserves` identifies the lowered value in a later model with
direct evaluation on the original source tree. It needs data and list
laws and the local form laws used by the emission.

For the parser, source selections, loading profiles and existing
specialized proofs see [Lem coverage](lem-coverage.md). These rules use
rank-one Core types. An erased product type alone cannot certify
source tuple grouping or choose between dictionaries for different
groupings. The [shape judgment](lem-classes.md#grouping-on-original-typed-expressions)
is additional evidence.
