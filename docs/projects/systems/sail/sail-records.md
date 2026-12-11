# Immutable records for a Sail source model

[Gray et al., *The Sail instruction-set semantics specification language*,
March 15, 2017, §4.1, p. 11](https://www.cl.cam.ac.uk/~pes20/sail/manual.pdf#page=11)
describes named immutable records, label reuse across declarations,
projection and functional update. Sections 5.6 and 6.2 give the
expression and declaration syntax. PDF SHA-256
`97d4361a8b3f40ec1d405525832ed7ad06f80be7143421ec3f246675bd800a49`.

## Schemas and values

Import [`Silmaril.SSA.Sail.Structured.Records.Thms`](../../../../Silmaril/SSA/Sail/Structured/Records/Thms.lean).
Use namespace `Silmaril.Sail.Structured.Records`.

* A `Layout` has a declaration name and ordered, unique labels.
  `Layout.make?` checks uniqueness. `l.find? name` returns a witness
  `f : Field l` exactly for a declared label. `s.code f` determines the
  field type in schema `s`. Distinct declaration names give distinct
  general record codes even when all field names and types agree.
* The caller supplies scalar codes `S` and their value family `V : S → Type`.
  A `PrimitiveSchema S` assigns these codes directly. A `GeneralSchema S`
  assigns `Code S`, which also admits nested named records. Primitive
  records are a library subset. The guide has one record grammar.
* `Record s V` assigns a value to every primitive field. General records
  use `Record s (Value V)`. `Record.pack` and `Value.unpack` are inverses
  for nesting a value at `s.asCode`.
* `Layout.checkLabels_iff` characterizes the full initializer name check.
  Every declared label must occur exactly once. Reordering names is allowed.
  This check does not rearrange or evaluate expressions.

## Field laws and embedding

`Record.replaces_iff` proves that `r.set f v` is the unique record that
returns `v` at `f` and agrees with `r` at every other field. Clients
can use `Record.get_set` and `Record.get_set_other` independently.

`PrimitiveSchema.embed` retains the layout, so both sides use the same
field witnesses. `Record.embed` wraps each value at its scalar code and
is injective. The two field laws for embedding are

```lean
r.embed.get f = .scalar (r.get f)
(r.set f v).embed = r.embed.set f (.scalar v)
```

The [checked example](../../../../Silmaril/SSA/Sail/Structured/Records/Tests.lean)
embeds flat boolean `Flags` inside `State` alongside a byte. It models
the value update corresponding to `{s with flags = {s.flags with carry = b}}`.
For arbitrary inputs it checks the new carry, the unchanged zero flag and
byte, and the original carry in `s`.

## Assumptions and next steps

A caller provides one resolved schema per declaration name in scope and
chooses which codes count as scalar leaves. There is no global declaration
environment or comparison algorithm for arbitrary field type assignments.
Nesting is inductive and acyclic. An empty layout is representable.
Unique labels and full construction are explicit restrictions of this core.

A later adapter can take eligible resolved `Silmaril.Sail.Source.Ty` codes
and supply their typed values. For example, it can admit bit, bool, singleton
integer and fixed-width bitvector leaves while retaining the resolved vector
shape. Numeric resolution, bounds and selection of the primitive subset
belong to that adapter. These modules depend only on Lean's standard library.

[Sail 2 at e9e7eb3](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/lib/type_check.ml#L2226-L2269)
checks the struct name, field accessors and missing initializer fields.
Its [interpreter](https://github.com/rems-project/sail/blob/e9e7eb3180b84176272905fc5afa00f7efdd901d/src/rocq/lib/Semantics.v#L1774-L1812)
evaluates the update base first and fields in written order. This core
makes no claim about duplicate-label behavior in either Sail version.

Independent pattern and expression semantics come next. Expression
evaluation and intrinsic erasure each need their own proof of commutation
with embedding. Neither follows from the field laws alone. Mutable
l-values (§5.3), polymorphic declarations (§4.2.5), typed undefined values
(§5.4), effects and SSA lowering are outside this core.

## Check

```sh
bash scripts/check-layout.sh
lake build --wfail +Silmaril.SSA.Sail.Structured.Records.Thms +Silmaril.SSA.Sail.Structured.Records.Tests
lake env leanchecker --fresh Silmaril.SSA.Sail.Structured.Records.Tests
```
