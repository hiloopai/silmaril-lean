# Byte layouts from Lean structures

Import [Derive](../../Silmaril/Prelude/ByteStruct/Derive.lean) where you declare
a record. The generated definitions and proofs use the ordinary
[typed layout](struct-layout.md) and [field codec](byte-struct-codecs.md) APIs.

```lean
module
public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.ByteStruct.Derive
@[expose] public section
open Silmaril

@[bytestruct]
structure Header where
  tag : UInt8
  count : UInt32

example (s : Header) :
    Header.getter.count.read? () (Header.layout.encode s) = some s.count :=
  Header.getter.count.read_encode s
```

The default uses Linux x86-64 System V Rust scalar sizes and alignments
with little-endian integer codecs. Fields stay in declaration order.
This defines a wire layout independently of Lean object storage and gives no
guarantees about Rust's unspecified `repr(Rust)` field order.

| Attribute option | Effect |
| --- | --- |
| `layout=profile` | Selects `ByteStruct.Alignment profile T` for each field type `T`. Widths come from the codecs. Use parentheses around compound terms. |
| `packed` | Sets outer alignments to one and removes tail rounding. Nested records keep their own images. |
| `dynamic` | Requests value-dependent lengths, including for abstract parameters. Selection is automatic for known variable fields such as `ByteArray`. |

`Header.layout` supplies placement, encoding and validity. `Header.field.count`
is a finite index. The typed `Header.getter.count` exposes the span and field
projection. Use `.read_valid h` for **any** valid buffer when the field has
singleton bytes and a decoder. A field read checks its own slice only.
Dynamic reads take a state determining the boundaries in place of `()`.
Whole-record reconstruction needs a separate `StructLayout.Reader`.

A fixed record gets `HasLayout`, `StaticStruct` and `Blob.Sized`. A variable record gets
`DynamicStruct` and `Blob.DynSized`. Padding is unconstrained in the full
image. Encoding chooses zeroes for outer gaps and each field's representative.
Singleton fields with provably gapless placement get `Blob.Bytes`, and fixed
ones also get `PackedStruct`. Natural fixed layouts are checked by reduction.
Dynamic layouts qualify when packed or when all alignments reduce to one.
Otherwise the full relation remains in force.

## C records and alternate ABIs

```lean
@[c_struct]
structure Stamp where
  tag : UInt8
  serial : UInt64

def i386 := Stamp.byteLayoutAt ScalarABI.Target.i386SysV rfl
def compact (s : Stamp) : StructLayout.Canonical i386.packed := ⟨s⟩
```

`Stamp.record` describes C type IDs. `Stamp.defaultLayout` uses x86-64 System V
unless `layout=profile` selects another default. `Stamp.layout abi` accepts
any `ABI.Aligned abi ScalarABI.CScalar`, including a custom table.
For another vocabulary of IDs, use `(Stamp.record.map code).layout abi`.
`CLayout.Record.layout_map` proves layout equality if the translation
preserves each leaf's size and alignment.
`CLayout.Ranked .long Int64` makes a C rank explicit. A concrete field
without a fixed codec yields geometry only. Use [C layout trees](layout-trees.md)
for named traversal via `treeOf Stamp` or `treeIn abi Stamp`. Both
attributes reject an existing default when deriving fixed geometry.

`@[c_struct]` checks the field declarations once. When they reduce to
products of leaves, it proves [conjunction evidence](layout-families.md#tree-projections)
for the default and every aligned ABI. Resolving sizes and adding labels
preserve this property.
For a polymorphic record, `ByteStruct.ReflectedField.Product T` supplies
the missing declaration proof at the use site. Scalars, vectors of products
and derived product records supply it automatically. Even an empty array
retains its element declaration for this check. An embedded union requires an arm choice
when flattening to a single struct.

`Stamp.byteLayout` uses the default. `byteLayoutAt abi widths` requires
equality of the ordered codec and ABI width lists. Use `rfl` when they
compute to the same numbers. `geometry` and `width_eq` certify the effective
field list and total size. Their `At` variants and `getterAt.serial abi widths`
work on the alternate schema.

**Nested records need an additional check.** `layout abi` recomputes C
geometry recursively. `byteLayoutAt` changes outer placement only and
calls the same field encoders. Even equal aggregate width and alignment
can hide a moved inner field. Compare `T.record.fieldStorage fromAbi`
with `T.record.fieldStorage toAbi` using `==`. This compares direct
widths and recursively records each descendant's size and effective
alignment. It assumes the field codecs already implement the starting
geometry and says nothing about changes in scalar interpretation.

The [nested regression](../../Silmaril/Prelude/ByteStruct/Examples.lean)
uses a 24-byte inner record aligned to 8 on both SysV and Win64.
Its count follows C `long` at byte 8 on SysV and byte 4 on Win64.
`SysVOuter.byteLayoutAt Target.win64 (by decide +kernel)` still writes the count at byte 8.
To switch recursively, declare `WinInner` with
`@[c_struct layout=Target.win64]` and `CLayout.Ranked .long Int32`.
Use `WinInner` as the field of a Win64 outer record. The example’s
`toWin64?` rejects a `long` outside the signed 32-bit range. The new encoder
writes the count at byte 4.

The default `Stamp` occupies 16 bytes, `i386` occupies 12 and `i386.packed`
occupies 9. Wrap the value in `Full L` or `Canonical L` to use another
layout without changing global instances. A nested wrapper uses the
alignment of its selected schema. For one layout,
[inclusion and normalization](../../Silmaril/Prelude/StructLayout/Morphisms/Thms.lean)
preserve and reflect image membership respectively. Changing layouts can
change the bytes even when the underlying value is unchanged.

## Projecting and rebuilding C record values

`@[c_struct]` creates a field tag for each direct data field. Tags belong to
the record declaration. The family key is a value of type
`Descriptor (Box T) "field"` in this example. `Box.FieldTag.item` identifies the
same position in every `Box T`.

```lean
module
public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.ByteStruct.Derive
@[expose] public section
open Silmaril ValueFamily

@[c_struct]
structure Box (T : Type) where
  count : UInt32
  item : T

example (T : Type) : El (Box.FieldFamily T) Box.FieldTag.item = T := rfl
example (T : Type) (b : Box T) :
    project (Box.FieldFamily T) Box.FieldTag.item b = b.item := rfl
example (T : Type) (b : Box T) :
    Product.assemble (fields (Box.FieldFamily T) b) = b :=
  Product.assemble_project b

example : Box.fieldIndex .item = Box.field.item := rfl
example : Box.fieldAt Box.field.item = .item := rfl
```

Use `tags=Columns` to choose `Box.Columns.item` as the tag name.
`fieldIndex_at` and `fieldAt_index` prove the two directions of the
declaration-order bijection. `fieldsNamed` proves every tag has a label.
A `NameRef` can additionally certify unique lookup by a specific string.
When every data field has the same declared type `α` and there is at least
one, the generator emits `fieldTypes_eq` proving `El` equals `α` at every
tag. Clients can use this proof for homogeneous indexing. The generator
leaves the record's `GetElem` instances unchanged.

C source names are optional. For example,
`@[c_struct c_tag="box" c_typedef="Box"]` associates the C tag and typedef
with both the carrier and its descriptor. `CName.Agrees` proves the two
declarations equal. Use `c_anonymous` for an explicitly anonymous record.
A typedef alone leaves the tag unknown. Explicit names are rejected if an
existing `HasCName` instance can apply to the carrier or its field descriptor,
including a conditional instance or one for a particular specialization.
Omitting all three options preserves existing names and allows later declarations.

`Intersection` projects any field. `ProjectFieldTo` also resolves when the
caller supplies the concrete result type. For nested projections, supply
the inner carrier as `project (T := Box UInt32) …` if Lean cannot infer
it from the outer field's type. Use qualified constructors such as
`Box.FieldTag.item` with the generic family operations.

`Product` reconstructs the record and proves both roundtrips. Proof fields
have no tags or positions. The generator can supply `True` and reflexive
equalities. For other invariants, or a public record with a private
constructor, it leaves assembly to the caller. Value operations need no
layout or byte instances on `T`. The attribute still checks the usual C
declaration requirements.

Import `Silmaril.Prelude.ValueFamily.Layout` for `SlotMap.field` and
`SlotMap.provider`. The generated slot map certifies the count, payload
types and labels against `CReflect.StructLike.fields`. Supply the actual
default or ABI-specific binding and its providers to preserve packing,
offsets and the selected profile. See the
[checked examples](../../Silmaril/Prelude/ByteStruct/Reflection/ValueExamples.lean)
for a custom default, an alternate ABI and a constrained record.

## Typed fields and pointer metadata

This example needs no byte codec for the context pointer.

```lean
module
public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.CReflect.Projection
@[expose] public section
open Silmaril CReflect ScalarABI

@[c_struct]
structure Handler where
  code : UInt8
  valid : code ≠ 0
  context : TypedPtr Unit

example (h : Handler) :
    (Handler.reflectedFields Handler.field.context).get h = h.context := rfl
example : (StructLike.fields Handler).type Handler.field.context = TypedPtr Unit := rfl
example : (shapeOf Handler).variants.count = 1 := rfl
example : CTypeLike Handler CScalar := inferInstance
example : ((bindingOf Handler).field (0 : Fin 1) Handler.field.context).offset = 8 :=
  by decide +kernel
example : ((bindingIn Target.i386SysV Handler).field (0 : Fin 1) Handler.field.context).offset = 4 :=
  by decide +kernel
example : (PointerMeta.fields Handler (0 : Fin 1)).direct = [1] := by decide +kernel
example : PointerMeta.Full Handler CScalar := inferInstance
#check_failure (inferInstance : PointerFree Handler)
#check_failure (inferInstance : PointerIn Target.i386SysV (TypedPtr Unit))
```

`T.reflectedFields` and `StructLike.fields T` preserve the stored field
names, Lean types and declaration order. `T.field.x` indexes both tables.
The first table also projects the value. Neither needs evidence about
polymorphic fields. The common index is `Fin count`, with inverse maps
`toFin` and `fromFin`. Import `Silmaril.Prelude.CReflect.Thms` for
`Slots.equivFin`. A record has one semantic variant of type `T`, with
no tag. The binding's `.flatten` keeps nested union choices lazy.

| Evidence | What it establishes |
| --- | --- |
| `HasBinding`, `HasBindingIn` | Field ordinals and labels match the C record. Projections give offsets and effective alignment under packing. |
| `CTypeLike`, `CTypeLikeIn` | Each selected child tree agrees with its C declaration after removing labels. Leaf IDs matter even at equal widths. |
| `PointerMeta.Full`, `PointerMeta.FullIn` | The selected field classifications and aggregate summary agree with the typed geometry. |
| `PointerFree` | The stored classification is free. All stored fields of a derived record must be known free. |

The default binding uses the record's selected ABI throughout, including
children with different defaults. A custom child tree can supply
`ByteStruct.ReflectedField.Matches abi T`. A conflicting tree can prevent
typed agreement while leaving the geometry binding available.

`PointerMeta.fields` lists direct pointer slots, indirect occurrences
inside by-value fields, their union (`either`), and unknown positions.
Child metadata is selected at the use site. With `[HasPointerInfo T]`
and `[PointerFree T]`, a generic payload of type `T` can contribute to
a record freedom proof, even if a concrete sibling gains its evidence
only in a later module. For a union stored by value, independently
typed arms contribute their own classifications alongside their fields.
An unknown or pointer-bearing arm prevents freedom even if every
payload field appears free. An empty `either` list alone cannot certify
freedom. `Vector T n` preserves the element schema and
names. A zero-length array stores no elements. `Blob.FixedBytes n` uses
an array of unsigned chars.

For symbolic data or callback slots, declare a C pointer leaf and
supply `PointerDecl P`. Its `target?` and `nullable?` annotations are
independent. Use `none` for each unknown annotation. The field is
direct even when both are unknown. With a runtime `Pointer P`, the
declaration can infer nullability and, given `PointerTo P`, the target.
For a reflected field type, use `inferInstanceAs (PointerDecl P)` if
instance search cannot reduce the index to the declared type `P`.
These annotations provide no address, null value, ABI or byte law.
Use `PointerDefault P` or `PointerIn abi P` for carrier width and
pointer-slot geometry. These classifications never follow a pointer
or establish target validity.

### Records with many distinct field types

Lean's default instance search allows 128 instances per solution. A
record with 32 distinct pointer targets can exceed this limit because
each type selects its own providers. Repeated field types share those
inputs. The [large record regression](../../Silmaril/Prelude/ByteStruct/Reflection/Distinct.lean)
checks 32 pointer targets and 32 fixed-byte lengths. Both records
derive at default limits. When all singleton fields have alignment
one, a padding theorem avoids reducing the entire placement plan.

For automatic `CTypeLike` and `PointerMeta.Full` queries, a local
`synthInstance.maxSize` of 256 suffices for both examples. If a
larger record also reaches the recursion limit, scope both options
to the affected command.

```lean
set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 4096 in
example : PointerMeta.Full Handles ScalarABI.CScalar := inferInstance
```

For repeated queries at default limits, cache the evidence for one
record and ABI in a local section. Applying a generated definition
directly gives each argument its own search.

```lean
section
open CReflect ScalarABI
local instance : PointerMeta.Children Handles := Handles.instPointerChildren
local instance : CTypeLikeIn Target.x86_64SysV Handles CScalar :=
  Handles.instCTypeLikeIn Target.x86_64SysV

example : CTypeLike Handles CScalar := inferInstance
example : PointerMeta.Full Handles CScalar := inferInstance
end
```

For the default, cache the ABI selected by the record. For a Win64
query, use `Target.win64` and `PointerMeta.FullIn Target.win64`.
Create the cache after selecting any local child providers. It captures
those choices, so end the section before changing them. Neither
approach changes the agreement proofs or global search limits.

## Parameters and checks

Stored fields must be independent of earlier values. A parent subobject
occupies one field. Recursive structures are rejected. `@[c_struct]`
omits proof fields, including proofs about earlier values, from every
stored table and getter. `@[bytestruct]` still rejects proof fields.
The generator specializes universe parameters to zero. Unresolved field
providers involving ordinary parameters become instance assumptions. An
abstract packed field requires `Blob.Bytes` in the absence of a known
representative. Polymorphic C fields can use `ByteStruct.CWidth`.

Derivation rejects an existing `CReflect.HasShape`, `CLayout.HasType`, `Blob.Image` or
`ByteStruct.Alignment profile` when it would install another instance
for that same role. Geometry-only derivation leaves byte providers and
alignments alone. The checks use Lean instance synthesis under the
parameters and field assumptions available at each step. A specialization,
an extra assumption or an instance introduced later can still create overlap.

See the [byte examples](../../Silmaril/Prelude/ByteStruct/Examples.lean),
[reflection examples](../../Silmaril/Prelude/ByteStruct/Reflection/Examples.lean)
and [diagnostics](../../Silmaril/Prelude/ByteStruct/Diagnostics.lean).
Build, audit and replay with the pinned toolchain.

```sh
set -e
lake build --wfail +Silmaril.Prelude.ByteStruct.Axioms +Silmaril.Prelude.ByteStruct.Diagnostics
lake env leanchecker --fresh Silmaril.Prelude.ByteStruct.Axioms
tests/formats/c-struct/check.sh
```

The [compiler comparison](../../tests/formats/c-struct/check.sh) emits
static assertions for two records, including a packed outer record and
a zero-length array. It checks GCC and Clang on x86-64 and i386 SysV,
and Clang on GNU Win64. It needs no target headers, linker or emulator.
