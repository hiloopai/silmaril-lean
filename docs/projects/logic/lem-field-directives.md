# Record field directives in the Lem linker

[Standard][standard] checks field declarations at their saved lexical
scope. Its two selections are HOL4 and Isabelle. The reference check
also inspects OCaml output. The common [field rules][defs] extend only
the declaration steps of the ordinary directive policy. They preserve
the runtime frame and allocate no ordinary constant.

## A name for a selector

An unrestricted `ascii_rep field` gives the selector a source
spelling as well as a display name. With `{hol}` the setting is only
for presentation on that target. An unrestricted spelling can shadow
an earlier field spelling. It cannot shadow a constant. This follows
Lem’s [separate field and value tables][names] and its
[unrestricted spelling rule][ascii]. Both tables may even contain the
same path.

`Standard.Linked.fieldAscii` recovers the original key from a job.
[Field.spellings, value_names and exported_shapes][thms] describe
lookup immediately after publication. The alias exports the selector
grouping from the subject’s module, including symbolic size indices
where present. It doesn't export the other members of that module.
The example exercises construction, projection and update through
`import`, `open import` and a qualified alias across a continuation.
A display-only spelling cannot be used in any of these expressions.
[Output.ofBuild][output] recovers each display name from the saved
scope and keeps field and function subjects distinct across files.

## A representation is external

```lem
type row = <| flag : bool; other : bool |>
declare ascii_rep field flag = `alias`
declare hol target_rep field alias r = r.other
let v = <| alias = true; other = false |>
let readField r = r.alias
let candidate r = r.other
```

At [the pin][lookup] the representation subject is a field descriptor.
The first formal receives the whole record. Any further formals consume
arrows of the field type. Lem [checks the replacement][rhs] at the
remaining result type. The [printer for a projection][projection] uses
a [field identifier][identifier]. On the example with all three
representations, the three outputs still project `flag` in `readField`
and `other` in `candidate`. These functions differ on `v`.

For an original selected occurrence, [termJob_iff][sites] supplies a
job. `Standard.Linked.fieldRepresentation` then recovers the canonical
slot of the allocated record, its full scheme, the source grouping,
formal checks and either a token-only site or a lowering of the curried
Lem expression. The lowering still holds in the final world at the
saved scope. A bare backend quotation, infix token or empty slot has
no checked Lem implementation. An empty slot leaves the ordinary
value table unchanged.

[Field.external_site][thms] places **every** selected field replacement
in `foreignSites`. The value retention table ignores the site even if
a constant has exactly the same path. The equation for an internal
function replacement still follows from `Standard.Linked.replacement`.
[Standard record selection][selection] continues to use the allocated
projection. To justify changing that projection at any type instance,
`Subject.agreement_iff` gives an exact criterion on the candidate
function. On every tuple of constructor inputs it must return the
component at the declared slot. The proof uses record extensionality
and projection after construction.

## Scope and replay

[The hooks][hooks] reject missing or size-indexed replacement subjects,
excess or repeated binders, mismatched grouping or types, duplicate
visible slots and direct references to the selector detected by the
symbol comparator. There is no global cycle or duplicate check over
hidden or future declarations. Lem [traverses representation
dependencies][cycles]. Arbitrary foreign expressions need separate
interpretations. The field hook declines special formats. Off-target
Lem substitutions have a separate [private check][private].

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Linker.Field.Tests
python3 -B tests/lem/field_directives.py
```

The [Lean tests][tests] prove success of both full example links, the
external classifications and different readings of the two allocated
slots on a constructed receiver. The source claim values are also
checked executably. [The comparison][oracle] builds the pinned Lem
compiler and uses the same inputs. It checks printed projections and
updates, executes the standalone OCaml example and checks six
diagnostics. It does not submit generated code to either prover.

[standard]: ../../../Silmaril/Logic/Lem/Standard/Thms.lean
[sites]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Sites.lean
[defs]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Defs.lean
[output]: ../../../Silmaril/Logic/Lem/Directives/Linker/Output/Check.lean
[hooks]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Hooks.lean
[thms]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Tests.lean
[selection]: ../../../Silmaril/Logic/Lem/Datatype/Adapter/Standard/Thms.lean
[private]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Replacement/Field.lean
[oracle]: ../../../tests/lem/field_directives.py
[names]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck_ctxt.ml#L113-L120
[ascii]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3067-L3099
[lookup]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2744-L2802
[rhs]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2698-L2741
[projection]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L2351-L2364
[identifier]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1466-L1467
[cycles]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast_syntax.ml#L1365-L1405
