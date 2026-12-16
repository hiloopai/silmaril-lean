# Typed pointer slots

`TypedPtr T` stores a `UInt64` in `.raw`. The target `T` is a phantom
type parameter. It may be incomplete, with no inhabitants, layout, codec or
equality procedure. Use `TypedPtr T W` to select another address domain.

## Declarations and runtime values

Import [Pointer.Defs](../../Silmaril/Prelude/Pointer/Defs.lean) for the
traits and [Pointer.Thms](../../Silmaril/Prelude/Pointer/Thms.lean) for
their laws. Neither import requires a byte codec.

| Evidence | Meaning |
| --- | --- |
| `PointerDecl P` | Direct pointer declaration. `target? P` and `nullable? P` may each be unknown. |
| `AddressWord W` | Positive byte width, bounded injective numeric address and exact partial zero constructor. |
| `Pointer P` | Runtime pointer with a particular address domain. |
| `PointerTo P` | Runtime pointer with associated type `PointerTo.Target P`. |
| `Pointer.LawfulNull P` | The existing `Null.null` has address zero. |
| `PointerWidth abi W` | The numeric domain's width equals the profile's C pointer size. |
| `PointerIn abi P` | Numeric width, selected size and alignment agree with the profile's pointer slot. |
| `PointerDefault P` | The default geometry and numeric width agree with the Linux x86-64 SysV pointer slot. |

A symbolic C declaration can supply only `PointerDecl`. For example, a
callback may have a known signature and no nullability qualifier.
`none` means unknown. Absence of any pointer metadata gives no evidence of
pointer freedom. The default runtime declarations use
`PointerDecl.ofTyped` or `PointerDecl.ofPointer`. An untyped pointer has
no inferred target. Explicit declaration annotations can override these
defaults. The runtime nullability theorems concern the named constructions.

```lean
import Silmaril.Prelude.Pointer.Thms
open Silmaril ScalarABI

inductive Connection
inductive Callback

instance : PointerDecl Callback := ⟨some (TypedPtr Connection → Int32), none⟩

example : PointerDecl.nullable? Callback = none := rfl
example : PointerDefault (NonNull (TypedPtr Connection)) := inferInstance
example : Pointer.address (Null.null : TypedPtr Connection) = 0 := rfl
example : PointerIn Target.i386SysV (TypedPtr Connection UInt32) := inferInstance
example : ¬PointerIn Target.i386SysV (TypedPtr Connection) :=
  fun h => (by decide : 8 ≠ 4) h.width_eq
```

`Pointer.nullable_iff` characterizes the existence of a value with address
zero. `Pointer.null?_eq_some` identifies that value exactly.
`AddressWord.HasNull W` makes the constructor total for `TypedPtr T W`.
`NonNull P` preserves the target and excludes zero when
`Pointer.LawfulNull P` holds. A user-defined null with a different address
cannot justify this instance. Plain `UInt64` and `UInt32` are address
carriers, with no automatic pointer designation.

## Geometry and encoding

A typed pointer declares the C `.pointer` leaf. Its [layout tree](layout-trees.md)
therefore describes the selected ABI even if the carrier cannot fit.
`TypedPtr.fits_iff` gives the exact additional width condition.
For example, the i386 tree of `TypedPtr T` describes a four-byte slot,
while its raw word still occupies eight bytes.

| Carrier | Linux x86-64 SysV and Win64 | i386 SysV |
| --- | --- | --- |
| `TypedPtr T` | Compatible, 8 bytes | Incompatible |
| `TypedPtr T UInt32` | Incompatible | Compatible, 4 bytes |
| `TypedPtr T VPtr48` | Compatible, 8 bytes | Incompatible |

[Pointer.Representation](../../Silmaril/Prelude/Pointer/Representation.lean)
preserves the raw Blob bytes and forwards checked decoding. The
`AddressWord.LittleEndian` certificate ties those bytes to the numeric
address and width. In combination with `PointerWidth` it provides
`ByteStruct.CWidth` for generic C fields. Matching x86 targets also get a
fixed model, exact mask with no padding and a selector. A mismatched width
prevents synthesis of the C width certificate and selected model.
There is no truncation. A custom ABI can certify width independently of
byte order. The built-in model instances cover the three listed targets.

## Virtual words

Import [Pointer.Typed](../../Silmaril/Machine/VirtualAddress/Pointer/Typed.lean)
for the [virtual address domains](systems/compositional-isa/virtual-address.md).
An `Address` is a numeric carrier. A `Ptr` is an untyped pointer whose
nullability equals its Boolean domain index. Nullable high-half and
interior forms admit zero. Their original unsigned 64-bit C leaf and
[exclusions](formats/fixed-width-niches.md) are unchanged.
`TypedPtr T (NonNull VPtr48?)` and `NonNull (TypedPtr T VPtr48?)`
both describe non-null pointers to `T`.
[Pointer.TypedRepresentation](../../Silmaril/Machine/VirtualAddress/Pointer/TypedRepresentation.lean)
adds encoding evidence for the virtual pointer family.

These contracts describe numeric values and object slots. They give no
referent, ownership, lifetime, mapping, provenance or permission to
dereference an address. A symbolic callback signature does not certify
function-pointer storage or a calling convention.

## Checks

[Codec-free examples](../../Silmaril/Prelude/Pointer/Examples.lean) and
[record and codec tests](../../Silmaril/Machine/VirtualAddress/Pointer/TypedExamples.lean)
cover opaque targets, incorrect nulls, contradictory widths and mismatched
alignment. Use the [pinned toolchain](../../lean-toolchain).

```sh
lake --wfail build +Silmaril.Machine.VirtualAddress.Pointer.TypedAxioms \
  +Silmaril.Machine.VirtualAddress.Pointer.Axioms +Silmaril.Prelude.ByteStruct.Examples
LEAN_NUM_THREADS=2 lake env leanchecker --fresh Silmaril.Machine.VirtualAddress.Pointer.TypedAxioms
```
