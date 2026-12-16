# Keep the choice of a C union arm

Two arms can store the same word at the same offset. A Lean value can still
remember which constructor was used. In `Silmaril.ValueFamily`, the family
key `F` determines the tags and the type of each payload. The key can be a
type or a value. It need not be the tag type.

[Value operations](../../Silmaril/Prelude/ValueFamily/CUnion/Defs.lean)
work without an order, names, a C layout or a byte codec.

| Carrier | Lean value | C storage when layout is available |
| --- | --- | --- |
| `CUnion abi F packed` | A tag and a value of its selected type | Overlapping alternatives, all at offset zero |
| `TaggedUnion abi F Code packed payloadPacked` | The same choice wrapped as `.payload` | A leading code and one complete union payload in an enclosing struct |

Each packing flag defaults to `false`. The ABI parameter selects the
default layout of this particular carrier. Existing declarations retain
their own defaults.

## Keep equal payloads distinct

```lean
module
import Silmaril.Prelude.ValueFamily.CUnion.Thms

open Silmaril Silmaril.ValueFamily

private inductive Limit
private instance : Family Limit := ⟨Fin 2, fun _ => UInt32⟩
private abbrev U := CUnion ScalarABI.Target.x86_64SysV Limit
private def lower (x : UInt32) : U := inject Limit (0 : Fin 2) x
private def upper (x : UInt32) : U := inject Limit (1 : Fin 2) x

example (x : UInt32) : (lower x).value = (upper x).value := rfl
example (x : UInt32) : lower x ≠ upper x :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg (getTag Limit) h)
```

Both carriers implement `Union`, `GetTag`, `Variant` and `Coproduct`.
The [core laws](../../Silmaril/Prelude/ValueFamily/Thms.lean) give
`LawfulTag` and, with decidable tag equality, `KnownArm`. An inactive arm
returns `none` with the canonical recovery operation.

Use `CUnion.of abi F x` or `TaggedUnion.of abi F Code x` to copy a variant.
From a lawful coproduct, `CUnion.iso abi F T` and
`TaggedUnion.iso abi F Code T` also give the inverse. Instance search can
supply these `LayoutIso` dictionaries. The inverses concern values only.
Equal C representations cannot tell you which constructor was used.

## Choose the physical declaration

[Layout](../../Silmaril/Prelude/ValueFamily/CUnion/Layout.lean) uses
`Ordered F` and `ArmLayouts abi F`. A family with `FieldLayouts abi F`
can store each arm independently. With `Labels F` and `FieldTrees abi F ι`,
[reflection](../../Silmaril/Prelude/ValueFamily/CUnion/Reflect.lean) preserves
each arm's provider and exposes a single field of its declared type.

A tagged layout additionally requires `HasLayoutIn abi Code` and
`StoredTags F Code`. The latter supplies an injective table indexed in
declaration order. Codes can be sparse and out of order. The stored code
is computed from the logical tag, so there is no second mutable choice.
`StoredTags.decode? F Code` looks up an already supplied code and rejects
unassigned codes. It reads no bytes and reconstructs no payload.

`TaggedUnion.tagOffset` is zero. `TaggedUnion.payloadOffset` includes any
gap needed for alignment. Outer packing changes placement of the code and
the whole payload. Payload packing changes alignment of the union members.
Neither removes padding inside a member. The [laws](../../Silmaril/Prelude/ValueFamily/CUnion/Thms.lean)
cover code lookup, arm bounds, offsets and separation of the two stored parts.

## Reuse a grouped constructor

The generated [database cell](../../Silmaril/Prelude/CUnion/Examples.lean)
has an arm with a count and a pointer. Its logical pair needs no independent
C layout. Use the checked field providers and member trees from the declaration.

```lean
module
import Silmaril.Prelude.ValueFamily.CUnion.Reflect
import Silmaril.Prelude.CUnion.Examples

open Silmaril Silmaril.ValueFamily ScalarABI
open Silmaril.CUnion.Examples (Cell)

private abbrev F := Cell.VariantFamily
private abbrev abi := Target.i386SysV
private abbrev arms := ArmBundle.of abi F Cell trivial
private instance : ArmLayouts abi F := arms.layouts
private instance : ArmTrees abi F CScalar := arms.trees
private abbrev Message := TaggedUnion abi F UInt16

example : LayoutIso Cell Message := inferInstance
example : CReflect.CTypeLike Message CScalar := inferInstance
example : (layoutOf Message).toPair = (12, 4) := by decide +kernel
example (x : Cell) : (TaggedUnion.of abi F UInt16 x).code = Cell.tagValue (Cell.variant x) := rfl
```

The generated `SlotMap` ties the family to the original order, types and
present labels. [ArmBundle.of](../../Silmaril/Prelude/ValueFamily/CUnion/Bundle.lean)
accepts a union or tagged binding and extracts just the payload. The last
argument proves the binding has arms. An enum or a struct cannot supply this
proof. The generated code table is available because `Cell` explicitly
declares a stored tag. A bare declaration provides no such table.

## Reuse a finite enum's codes

Import [CUnion.Enum](../../Silmaril/Prelude/ValueFamily/CUnion/Enum.lean)
to obtain `StoredTags` for a finite enum family. The table uses declaration
order, even when the sorted set of integer codes has a different order.
`encode_enum` and `decode_enum` prove agreement with the enum's own
assignment and decoder. This optional import adds no layout for a payload
and makes no claim that scalar enum storage has a tagged record's layout.

```lean
module
import Silmaril.Prelude.ValueFamily.CUnion.Enum
import Silmaril.Prelude.CEnum.Examples

open Silmaril.ValueFamily Silmaril.CEnum.Examples

example : StoredTags Success.VariantFamily Int32 := inferInstance
example : StoredTags.encode Success.VariantFamily Int32 Success.row = 100 := rfl
example : StoredTags.decode? Success.VariantFamily Int32 1 = none := by decide +kernel
```

## Run the checks

See [grouped arm checks](../../Silmaril/Prelude/ValueFamily/CUnion/Grouped.lean)
for both ABIs and nested padding, and
[independent arms](../../Silmaril/Prelude/ValueFamily/CUnion/Examples.lean)
for keys sharing tags, absent metadata and indistinguishable payloads.
The interfaces provide no quotient, byte image or active-arm inference from
untagged storage.

```sh
lake build --wfail +Silmaril.Prelude.ValueFamily.CUnion.Axioms
lake env leanchecker --fresh Silmaril.Prelude.ValueFamily.CUnion.Axioms
```
