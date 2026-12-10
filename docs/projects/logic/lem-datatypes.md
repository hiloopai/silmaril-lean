# Lem type groups

Import [`Silmaril.Logic.Lem.Datatype`](../../../Silmaril/Logic/Lem/Datatype.lean)
to check an ordered sequence of parsed declarations and build a model of the
generated Core operations. The [worked example](../../../Silmaril/Logic/Lem/Datatype/Examples.lean)
uses the following mutual group, a sized alias and a later wrapper.

```text
type packet ''n 'a = vector 'a (''n + 1)
type cell ''w 'a = <| payload : 'a; next : term 'a ''w |>
and term 'b ''k =
  | End
  | More of cell ''k 'b * nat * term 'b ''k * list (nat * term 'b ''k)
  | Chunk of packet ''k 'b
type box 'b = Box of term 'b 4
```

The example registers a vector interpretation, infers the type arguments
of the exported symbols, updates a cell and puts the result inside a box.
The [pattern compiler](lem-patterns.md) then extracts a number from a nested pair.

```lean
module
import Silmaril.Logic.Lem.Datatype.Examples
meta import Silmaril.Logic.Lem.Datatype.Examples

open Silmaril.Logic.Lem.Datatype

#guard (Examples.run
  "Box (More <| payload = true; next = End |> k End [(n,End)]) -> n | _ -> 0").toOption
  == some (some 42)
```

## Interface to a linker

The [Lem manual](https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html#type-definitions-1)
describes types and definitions in §§7.3 and 7.7. The implementation follows
the pinned [two passes](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2019-L2237)
and [mixed argument grammar](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L235-L311).

1. Supply a module path and [`Source.Env`](../../../Silmaril/Logic/Lem/Datatype/Source/Types/Defs.lean).
   `initial` includes `bool`, `nat` and `list`. Use `external` for imported
   nominal families. Keep the canonical heads in `heads` even when their
   unqualified spellings are hidden. Reserve existing value and field names
   in `ctors` and `fields`. Names are lists of components.
2. Pass the payload of `Surface.DeclNode.types` to
   [`Source.elaborate path env ds`](../../../Silmaril/Logic/Lem/Datatype/Source/Check.lean).
   A successful [`Batch`](../../../Silmaril/Logic/Lem/Datatype/Source/Defs.lean)
   carries a derivation of `DeclaresAll`, a `BodyOf` proof for each inductive
   member and a finite constructor witness for each sort. Use `batch.env` for
   subsequent declarations.
3. For a sequence in one scope use [`Source.elaborateGroups`](../../../Silmaril/Logic/Lem/Datatype/Source/Groups/Defs.lean).
   `Source.typeGroups file` selects only top-level type declarations. Use that
   shortcut only if intervening declarations do not affect resolution.
   `gs.install I` constructs the final type table. `gs.realizes I` proves it
   realizes every group. Opaque declarations register names and use the
   client's interpretation in `I`.
4. `gs.entry? op sizes key` returns an ordinary `Elaboration.Entry` for
   [Core inference](lem-inference.md). Use `.ctor` with the constructor name,
   `.record` with the type name, and `.get` or `.set` with the field name.
   Supply numeric arguments in numeric-slot order. A constructor takes one
   curried argument per source slot. A setter takes the record then the
   replacement. A field index from `Group.field?` identifies the single record
   tag and slot. Record literal elaboration must reorder named assignments into
   declaration order.
5. [`gs.resolver`](../../../Silmaril/Logic/Lem/Datatype/Patterns/Groups.lean)
   extends a `Pattern.Resolver` given an inclusion of the generated model and
   functions resolving constructor and field keys. The scrutinee determines
   all type and numeric arguments, including phantom parameters.

The [file linker](lem-elaboration.md) currently requires an interpretation
at every type table. Generated operators need the installed carriers. The
entry and resolver APIs work at that table. Automatic file linking still needs
to carry this requirement through its worlds, imports and scope changes.

## Admission and semantic guarantees

- [`Forms`](../../../Silmaril/Logic/Lem/Datatype/Source/Types/Defs.lean)
  checks names relative to the visible table, argument kinds and arities.
  Alias bodies see earlier declarations. Record and variant bodies see the
  complete group. [`Arg.expand_erase`](../../../Silmaril/Logic/Lem/Datatype/Source/Types/Defs.lean)
  relates alias expansion to simultaneous Core substitution at every numeric
  assignment, using [`Numeric.Ty` and the shared length checker](lem-numeric.md).
  `FieldOf` preserves that specialized type at the original slot.
- [`Group.check_iff`](../../../Silmaril/Logic/Lem/Datatype/Model/Thms.lean)
  characterizes acceptance by distinct heads, freshness relative to the
  external heads and nonempty finite tree carriers at any pointed assignment.
  A product needs both witnesses. A list can start empty. Each round keeps
  existing witnesses and tries constructors using the previous round's
  witnesses. If a round adds nothing, structural induction rules out every
  missing sort. The number of members therefore bounds the search.
- [`Groups.eval_extend`](../../../Silmaril/Logic/Lem/Datatype/Source/Groups/Thms.lean)
  preserves old evaluation across the change of type table. `SchemesOver`
  restricts old symbol types to the original heads. `TermOver` checks type
  arguments, binder domains and application result types. Local values must
  agree up to type transport. For one batch, [`eval_liftEnv`](../../../Silmaril/Logic/Lem/Datatype/Extension/Thms.lean)
  constructs that transport from an old context. With the final table fixed,
  `gs.model` takes a base term model and `gs.reduct` recovers it exactly.
- [`Realizes.out`](../../../Silmaril/Logic/Lem/Datatype/Model/Defs.lean)
  is a bijection from each nominal carrier to its tagged, typed fields.
  The generated model satisfies injectivity, disjointness, exhaustiveness,
  record reconstruction and update laws. [Mutual induction and fold uniqueness](../../../Silmaril/Logic/Lem/Datatype/Induction/Thms.lean)
  traverse every recursive position in products and lists. The simultaneous
  fold is a shallow Lean operation.
- [Curried and tuple introduction](../../../Silmaril/Logic/Lem/Datatype/Operators/Thms.lean)
  agree. [`payload_at`](../../../Silmaril/Logic/Lem/Datatype/Patterns/Thms.lean)
  proves the test and selector jointly invert introduction at every instance.
  A selector is total and its value on a miss is unused. The views carry no
  automatic coverage routes. [`hol_read_write`](../../../Silmaril/Logic/Lem/Datatype/ToHOL/Thms.lean)
  transfers the field equation to the induced internal HOL model.
- [`Simple.ctor_type`, `encode_node` and `encode_bijective`](../../../Silmaril/Logic/Lem/Datatype/Simple/Thms.lean)
  relate the [original simple API](lem-core.md#simple-inductive-datatypes)
  to singleton groups. Its existing W-type fold implements the bijection.

## Scope

Independent fields can contain any Core type, including functions and
applications of existing operators. Inductive members of one group must
have equal counts of type and length parameters. Order between the two
kinds and parameter names may differ. After alias expansion, references
within the group must preserve each slot syntactically. Recursion is
supported directly and inside lists and products. Changes of parameters,
dependent indices, recursion under arrows or other nominal operators and
open length constraints are rejected or outside the input grammar.

The caller supplies name visibility, external carriers and any target
representation laws. A name restriction on a nominal declaration is
metadata. This checker does not apply its regular expression to later
bindings. Formation uses a configurable nesting limit in `lowerType`.
The carrier and operator laws do not certify the upstream parser, other
declarations in a file or an external HOL backend.

## Reproduce

```sh
targets='+Silmaril.Logic.Lem.Datatype.Tests +Silmaril.Logic.Lem.Datatype.Simple.Thms +Silmaril.Logic.Lem.Datatype.ToHOL.Thms'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
python3 -B tests/lem/datatypes.py
```

The [replay](../../../tests/lem/datatypes.py) fetches Lem at
[`3802cb04b5`](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd)
and accepts a local checkout as its optional argument. It checks 108 groups
with 123 declarations from seven files, including the entire top-level type
projection of [OCaml Light](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem).
It constructs a value and checks its tag for each of 205 introductions, using
Boolean type arguments, width four and the field points. The last two groups
of [the Coq fixture](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/coq_test.lem)
and 23 upstream negative snippets must produce the expected diagnostics.
These are regression checks on the type projection in supplied environments.
