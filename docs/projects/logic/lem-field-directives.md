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

## Original operands in a whole-source tree

Import [Field.Whole.Check][reader]. Use `reader prepared assignment`
with the [Whole reader][whole]. Its declaration callback uses the
actual `CheckedInstallation` and extension. It declines unrelated
declarations. `contract` and `law` describe, respectively, the
allowed typing plans and the match required of the chosen trees.
To retain a client’s expression reader, use
`client.union (Field.Whole.reader prepared assignment).install`.
[Reader.union][union] requires the chosen component to authorize
the plan and justify the same trees.

[Standard.Prepared.fieldPolicy][standard] rules out competing direct
declaration rules and recovers the dedicated step with its exact
premise list. [Field.Whole.covered_iff_supplied and ready][coverage]
apply when the preceding world has this Standard policy, the node
is a field directive, and the transition is authorized. Under those
hypotheses, coverage is equivalent to `Supplied`. When supplied,
the original operand trees exist and satisfy the matching law.

| Selected declaration | Additional evidence for coverage | Meaning of the tree |
| --- | --- | --- |
| ASCII spelling, infix notation, empty slot | None | No operand. A checked field step and frame equality are still required. |
| Lem expression | None | One parametric judgment on the written RHS at the preceding globals. |
| Bare backend quotation | A symbol assignment at the residual type | One foreign leaf in the same local context. |

For a Lem expression, the checker splits the allocated selector
scheme and grouping once per formal. It checks the open RHS once.
[Formals.lowers][formals] recovers the curried lowering used by
`Standard.Linked.fieldRepresentation`. The [context laws][values]
give the order of the local indices and the remaining arrow count.
[Origin.validates and body_eval][coverage] recover the lowered
premises and compare the closed candidate with the matched original
tree in any later model whose reduct has the standard data and list
operations. Adapter nodes use their checked terms and exact children.
This result ranges over all type assignments. It does not assert
uniqueness of elaboration.

For a quotation, [Assignment][profile] is a partial function of
preceding world, target, backend text and number of type parameters.
Its result is a Core reference including all type arguments. The
instance must have the remaining type after the written formals.
The symbol can be anonymous. The table cannot assign different
instances to the same entry. [install_identity and assignment_install][coverage]
show that any successful call to the field hook returns the same
world and the identity extension. Every entry of any such table
therefore agrees across this installation, even a missing entry.
The lexical alias still takes effect on publication. Authorization
alone gives frame equality. For a longer link, `Assigned.runtime` preserves the symbol’s
interpretation through any continuation. `Assigned.map_eq` allows
reuse of a later table when its entry equals the image of the same
reference. With `unassigned`, coverage of a quotation is impossible.
A supplied entry interprets the text in this model only. It gives no
proof of the backend name's meaning in an external prover, no
equation with the selector, and no permission to change the projection.

## Field jobs in an extended linker policy

[OwnsAt][profile] concerns one declaration, publication, scope and
pair of frames. It excludes direct authorization and requires that
each rule step implies a field step on the **same list of premises**.
With that inversion, the actual policy and authorization,
[`covered_iff_suppliedAt` and `readyAt`][coverage] give the same
assignment criterion and matching guarantee as for Standard.
For any particular field step with lowered premises and the
required assignment, `matches_step` gives an origin with exactly
those premises and matching trees. This includes the open term
of a Lem replacement. There is no second lookup of that term.

For a whole link, `Owns` requires this inversion at field sites only.
`OwnsAt.union_iff` requires it on **both** sides of a policy union.
Forward inclusion of Standard allows additional rules, including
ones that could omit an operand. Import [Field.Whole.Supplement][supplement]
for the two policies restricted to recursive values and mapped
relations. For a prepared Standard policy `p` and the requested
recursive keys `want`, use the following in the field namespace.

```lean
let own := (Owns.written want).union (.standard p) rfl
let fields := Reconstruction.Whole.Bundle.ofReader (readerWith own assignment) p.types
(Reconstruction.Whole.Bundle.nominal p want).union fields
```

For `Bundle.mappedNominal` use `(Owns.mapped level).union own rfl`.
Pass the combined installation callback to `Guarded.readerWith`.
The Standard reader specializes the same check. The field reader
does not authorize new rules or change the scheduled program.

The [two-file test][supplement-tests] checks a written tree traversal,
an ASCII alias, a Lem replacement using the traversal via a Boolean
helper and a quoted replacement. The kernel checks the selected
jobs and matching batch on both targets. Omitting the quotation's
assignment or assigning the traversal itself at the wrong type
loses exactly that site. A competing rule that drops a Lem premise
cannot satisfy `Owns`. The imported projection returns true and
the candidate returns false in the executable Lean and OCaml checks.

## Combining field and function directives

[Field.Whole.Union][separation] proves that the
[general directive contract][ordinary] cannot authorize field ASCII
or any field term representation. Its header requires a function
subject for every replacement and operator. Its ordinary metadata
rule excludes fields even if the value table contains the same key.
This holds for any expression profile.

`Union.general_declines` applies to every installation reader for
that contract, including `Linker.Whole.builtin`. With a second
component, `Union.matches_iff` recovers its exact plan and trees.
With the field component, `Union.covered_iff_supplied` keeps the
same assignment criterion for every authorized Standard field job.
These results concern the specified contracts. A client that admits
another overlapping contract must also justify that branch.

The [mixed example][mixed] uses [Guarded.reader][guarded] for
expression jobs. It combines the ordinary directive, datatype and
field callbacks with `ReaderAt.union`. An imported function and
a function-valued field both use the alias `choose` and the same
identity token (`I` or `id`). Without the field assignment, no
whole-source typing exists under these three contracts. Supplying the preceding identity
symbol at the Boolean instance yields matching trees for both files.
The kernel checks its action on every Boolean and the values of
both original assertions. The ordinary call returns true. Applying
the selector to a record holding a constant false function returns
false. The proof compares the actual second claim with the allocated
operations, then uses projection after construction. The pinned
outputs retain this distinction. The false assertion is intentional.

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
lake build --wfail +Silmaril.Logic.Lem.Directives.Linker.Field.Tests \
  +Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Tests \
  +Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Mixed \
  +Silmaril.Logic.Lem.Directives.Linker.Field.Whole.SupplementTests
python3 -B tests/lem/field_directives.py
```

The [Lean tests][tests] prove success of both full example links, the
external classifications and different readings of the two allocated
slots on a constructed receiver. The source claim values are also
checked executably. The [whole-source tests][example] certify the
three selected field sites on each target. They interpret HOL4 `F`
and Isabelle `False` using a preceding Boolean definition, prove
its value, check the same reference in the final world, and reject
a missing or list-valued assignment.
Composing this callback with the datatype reader yields a matching
tree for the whole parsed file. With no assignment there is no
whole-file typing under this union, independently of reader search.
[The comparison][oracle] builds the pinned Lem
compiler and uses the same inputs. It checks printed projections and
updates, executes two OCaml examples and checks seven
diagnostics, including incompatible nested and flat tuple arguments. It does not submit generated code to either prover.

[standard]: ../../../Silmaril/Logic/Lem/Standard/Thms.lean
[sites]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Sites.lean
[defs]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Defs.lean
[output]: ../../../Silmaril/Logic/Lem/Directives/Linker/Output/Check.lean
[formals]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Formals.lean
[profile]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Defs.lean
[values]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Values.lean
[coverage]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Thms.lean
[supplement]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Supplement.lean
[supplement-tests]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/SupplementTests.lean
[reader]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Check.lean
[example]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Tests.lean
[union]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Union.lean
[whole]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Read.lean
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
[separation]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Union.lean
[ordinary]: ../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Defs.lean
[mixed]: ../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Mixed.lean
[guarded]: ../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Guarded.lean
