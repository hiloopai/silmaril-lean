# Reading and rebuilding reflected values

Use [value families](value-families.md) to work with Lean values and
[C reflection](c-reflection-guide.md) to inspect their selected storage.
A descriptor `F : Fam` selects a tag type `Tag F` and a payload type
`El F t` for each tag. One `FamilyClass Fam` interprets every value of
`Fam`. Two families can share tags while giving them different
payload types and metadata.

## Project a field and reconstruct a record

The [Linux provider](formats/libc-reflection.md) uses `@[c_struct]`.
Its generated `FieldFamily` works with the original record and a generic
[CStruct](value-family-cstruct.md). Spell out the tag when Lean cannot infer a constructor through
`Tag F`.

```lean
module
import Silmaril.Prelude.LibC.Linux.Defs
import Silmaril.Prelude.ValueFamily.CStruct.Index

open Silmaril ValueFamily LibC.Linux
abbrev F := FutexWaitv.FieldFamily

example (x : FutexWaitv) :
    project F FutexWaitv.FieldTag.uaddr x = x.uaddr := rfl

example (x : FutexWaitv) :
    x[fieldKey F FutexWaitv.FieldTag.uaddr] = x.uaddr := rfl

example (x : FutexWaitv) (s : CStruct ScalarABI.Target.i386SysV F) :
    let e := CStruct.iso ScalarABI.Target.i386SysV F FutexWaitv
    (e.toFun x).get FutexWaitv.FieldTag.uaddr = x.uaddr ∧
    e.invFun (e.toFun x) = x ∧ e.toFun (e.invFun s) = s :=
  ⟨rfl, LayoutIso.left_inv x, LayoutIso.right_inv s⟩

abbrev Time := KernelTimespec.FieldFamily
local instance : Uniform Time Int64 := ⟨KernelTimespec.fieldTypes_eq⟩

example (x : KernelTimespec) :
    let s := CStruct.of ScalarABI.Target.x86_64SysV Time x
    s[1] = x.tv_nsec ∧ s[fieldAt Time 2] = x.tv_sec ∧ s[2]? = none :=
  ⟨rfl, rfl, rfl⟩

example (s : CStruct ScalarABI.Target.x86_64SysV Time) (n : Nat) (h : n < Ordered.count Time) :
    HEq (s[n]'h) (s[fieldAt Time ⟨n, h⟩]) :=
  CStruct.getElem_eq_get s n h
```

`Intersection` gives every projection. The `fieldKey` expression needs
only the selected `ProjectField`. The isomorphism uses `Product`,
which accepts every tuple and proves both inverse laws. It
copies values. It makes no claim about i386 kernel compatibility.
A [record with a proof field](../../tests/formats/value-family/ValueFixture.lean)
can have projections without a total constructor. Use `PartialProduct`
when a checked constructor rejects inadmissible tuples.

`KernelTimespec` has two fields of type `Int64`. The
[generated proof](byte-struct-derive.md) supplies `Uniform` locally.
**A numeral passed to `fieldAt` can wrap.** The argument has type
`Fin (Ordered.count F)`. Lean reduces a `Fin` literal modulo the
positive count, so `fieldAt Time 2` selects slot 0. For an ordinal
`n : Nat`, use `s[fieldAt F ⟨n, h⟩]` with `h : n < Ordered.count F`.

For uniform fields, `CStruct.Index` also accepts `s[n]'h` with that proof
or `s[n]?` for a runtime bounds check. The last example uses `HEq`
because the tag determines the type on the right. Use `fieldView F x`
to choose a family for numeric indexing on other carriers.

## Choose an interpretation

The [SQLite consumer](../../tests/formats/value-family/HeaderValues.lean)
defines one descriptor type `View`. Its three values select different
projections from the same raw header.

| Descriptor | Tags | Payload |
| --- | --- | --- |
| `View.octets` | 23 header fields | Exact bytes, with width determined by the field |
| `View.numbers` | The same header fields | Unsigned integer |
| `View.page` | `Fin 1` | Unsigned page-size code |

`OrderedFamilyClass View` supplies a count and inverse ordinal maps
for each descriptor. The page-size code is field 1 of `numbers` and
field 0 of `page`. It is the big-endian wire value, before the special interpretation of
1 as 65,536 bytes. The byte family also has a source span for each tag.
A `Push` in the consumer moves a selected field into the right arm
of `Pair View.page F` for an arbitrary `F : View`. These projections
do not construct a validated database header.

Use `x[fieldAt F i]` for an ordinal whose payload type depends on
`i`. Finiteness alone gives no declaration order. A [mixed argument
list](../../Silmaril/Prelude/ValueFamily/DescriptorExamples.lean) can use
`Positional` for a dense subset and labels for the remaining tags.

`SlotMap` checks declaration order, types and present labels.
`FieldLayouts.ofProviders` and `FieldTrees.ofProviders` reuse the
supplied typed dictionaries. The consumer proves that the resulting
`CStruct` has the original header layout and rejects a conflicting label.
For independent validation, [pin your own provider](c-reflection-guide.md#check-a-field-against-your-own-abi-provider).

## Combine or move values

The [importing tests](../../tests/formats/value-family/ValueImports.lean)
pair two readings labelled `value`. The left and right tags of
`Pair F G` remain distinct. `Pair.join` and `Pair.split` convert between
a tuple for the combined family and a pair of tuples. With fields of
types `UInt8` and `UInt64`, the combined record occupies 16 bytes on
x86-64 System V, 12 on i386 and 9 when packed. Pairing fields flattens
declaration order. Nesting whole records can retain internal padding.

| Operation | Direction of values |
| --- | --- |
| `Push F G` | Moves a tagged payload from F to G. |
| `Pull F G` | Reads a tuple for G to produce a tuple for F. |

Both [maps](value-family-algebra.md) send a tag of F to a tag of G. Their fibre maps run in opposite
directions. Use `Reindex` with equivalences of tags and payloads for
reversible changes. Check order, names and layout separately.

### Pair with an empty family

`Nil` contributes no fields. On either side it preserves the other
family's leaf IDs, even when they are custom. Here the IDs distinguish
seconds from nanoseconds while both fields keep the System V `Int64`
layout. The last example checks size and alignment in bytes for the
Linux record and both pairings.

```lean
module
import Silmaril.Prelude.LibC.Linux.Defs
import Silmaril.Prelude.ValueFamily.CStruct.Pair
import Silmaril.Prelude.ValueFamily.CStruct.Reflect

open Silmaril ValueFamily LibC.Linux
abbrev F := KernelTimespec.FieldFamily
abbrev sysv := ScalarABI.Target.x86_64SysV

local instance layouts : FieldLayouts sysv F :=
  ⟨fun t => by cases t <;> exact (inferInstance : HasLayoutIn sysv Int64)⟩

local instance : FieldTrees sysv F KernelTimespec.FieldTag where
  atTag t :=
    letI := layouts.atTag t
    ⟨.leaf t (layoutIn sysv Int64), by cases t <;> rfl⟩

example (t : KernelTimespec.FieldTag) :
    (fieldProvider sysv (Pair Nil F) (Sum.inr t)).tree = .leaf t (layoutIn sysv Int64) ∧
    (fieldProvider sysv (Pair F Nil) (Sum.inl t)).tree = .leaf t (layoutIn sysv Int64) :=
  ⟨rfl, rfl⟩

example : (layoutIn sysv KernelTimespec).toPair = (16, 8) ∧
    (layoutOf (CStruct sysv (Pair Nil F))).toPair = (16, 8) ∧
    (layoutOf (CStruct sysv (Pair F Nil))).toPair = (16, 8) := by decide +kernel
```

Two nonempty sides need a common leaf type. A pair of `Nil` units
defaults to `ScalarABI.CScalar`. To select another type `ι` locally, use
`letI := FieldTrees.empty abi (Pair Nil Nil) ι`.

## Distinguish alternatives

A [generated union](formats/c-union.md) can retain the constructor of a
Lean value even when its C payload has no stored tag. `KnownArm` recovers
a payload given the arm used. `LawfulTag` requires every injected payload
to report the right arm. `Coproduct` additionally provides a two-sided
inverse with the dependent sum of payloads.

The consumer uses [ArmBundle.of](value-family-c-unions.md) to select the overlapping arms of
`Mark`. Both carry `UInt32`. The generic `ValueFamily.CUnion` has
four-byte storage on x86-64 System V. The explicitly tagged declaration
supplies `StoredTags` for its `UInt16` codes. A `TaggedUnion` with those
codes and natural alignment occupies eight bytes. Both retain the logical
choice. The consumer proves that no function of the payload bytes alone
can always tell `begin` from `finish`.

The fixture gives the Lean record `Positive` the [C tag](c-names.md)
`positive_count`. Both `Positive` and `Positive.FieldFamily` report
that spelling. On `Mark`, `c_anonymous c_typedef = "mark_t"` refers to
the outer C struct. `cNameOf Mark.VariantFamily` agrees with `cNameOf Mark`.
The inner union gets no name. A C aggregate tag, a typedef, a logical
arm and a stored code are separate pieces of information.

For a [closed enum](c-enum.md), `CEnum.variant` gives declaration order.
`CEnum.sortedCodes` gives the strictly increasing list of integer codes.
The test declares 17 before −4 and checks that 252 does not wrap to −4.
The payload-bearing source does not acquire a closed enum inverse.

## Run the checks

```sh
tests/formats/value-family/check.sh --lean
RUSTUP_TOOLCHAIN=1.100.1 tests/formats/value-family/check.sh --pinned
```

The Lean check compiles the guide examples and importing tests with warnings
as errors, then audits and replays the importing tests. The pinned check
also replays their import closure in a fresh kernel, checks the topic audits
and runs the [C reflection suite](c-reflection-guide.md#run-the-checks).
