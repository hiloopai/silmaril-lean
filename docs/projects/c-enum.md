# C integer tags and bitflags

Use `@[c_enum]` when a C interface or file format specifies the integer
kind and the code of each constructor. The declaration describes the
discriminant. It makes no assumptions about a C compiler's choice of enum
width, the Lean runtime representation, byte order or payload storage.

```lean
module
public import Silmaril.Prelude.CEnum.Thms
import Silmaril.Prelude.CEnum.Derive

@[expose] public section
open Silmaril

@[c_enum Int32 (row = 100, done = 101)]
inductive Step (α : Type) where
  | row (data : α)
  | done

example (s : Step String) : (s : Step.Tag) = CEnum.project s := rfl
example (s : Step String) : (s : Int32) = CEnum.flatten s := rfl
example : CEnum.decode (T := Step String) (100 : Int32) = some Step.Tag.row := rfl
example : CEnum.decode (T := Step String) (1 : Int32) = none := rfl
```

## Choosing the carrier

| Carrier | Meaning |
| --- | --- |
| `T` | The original Lean value, including any payload |
| `CEnum.Tag T` | The closed constructor vocabulary |
| `CEnum.Closed T` | An integer with a proof of `CEnum.Valid T` |
| `CEnum.Open T` | Any integer of the selected kind, with a partial `.known?` view |
| `CEnum.Code T` | The integer type itself |

For a parameter-free enumeration in `Type`, the tag is the enumeration
itself. If the type has parameters or constructor fields, the generator
creates a separate `T.Tag` with nullary constructors, its own `CEnum`
and decidable equality. Projection ignores every field. For example,
`Step.Tag.row` is valid even when the row type is empty.

`flatten x` is `encode (project x)`. The generated coercions to the tag
and then to the integer compute this same function. Conversion through
the closed or open carrier also preserves the code. Use `decode (T := T)`
with an explicitly typed integer when several enums use the same kind.
The decoder searches the tag list in declaration order. A successful
result re-encodes to exactly the input. Validity is decidable and means
the decoder succeeded. `toClosed` and `ofClosed` are mutual inverses.
[Optional Mathlib equivalences](../../Silmaril/Prelude/CEnum/Equiv.lean)
package these laws as `tagEquiv`, `openEquiv` and `CFlags.Set.wordEquiv`.

Before installing any instances, the attribute checks for an existing
cast from the source type to the chosen integer. It rejects casts that
Lean can synthesize for an arbitrary value, including `Coe` and
`CoeTC` chains. It also rejects matching `CoeDep` declarations, even
for a single constructor or payload value. This check is conservative
and does not compare the existing cast's output with the table.
It uses the current scope and the inductive's abstract parameters.
Later imports, local overrides, new instances or parameter specializations
can change which cast Lean inserts. Use `CEnum.flatten` explicitly when
the selected coercion is uncertain.

[The ELF header view](../../Silmaril/Elf/CAbi/Header/Enum.lean) reads
`Elf64_Ehdr.e_type` as an open `UInt16` code. It recognizes `ET_NONE`
through `ET_CORE`, including `ET_REL`. Every larger code, including both
OS- and processor-specific ranges, yields `none` and remains available
in `.raw`. See the [gABI file types](https://gabi.xinuos.com/elf/02-eheader.html).

## Constructor order and typed indexing

`@[c_enum]` derives `CEnum.Ordinal T` in constructor declaration order.
Reordering the integer table leaves the ordinals unchanged. Ordinals start at
zero and need not be valid codes. For the `Step` declaration above,

```lean
example : CEnum.variant (Step.row "abc") = (0 : Fin 2) := rfl
example : CEnum.codeAt (Step String) (0 : Fin 2) = (100 : Int32) := rfl
example : CEnum.index? (Step Empty) (101 : Int32) = some (1 : Fin 2) := rfl
example : CEnum.index? (Step Empty) (0 : Int32) = none := rfl
example : CEnum.nameAt (Step Empty) (0 : Fin 2) = "row" := rfl
```

`Ordinal.index` and `Ordinal.tagAt` are mutual inverses on the nominal
tag and `Fin (Ordinal.count T)`. The [laws](../../Silmaril/Prelude/CEnum/Finite/Thms.lean)
identify `codeAt T (variant x)` with `flatten x`. Looking up an integer
returns an index exactly when the code at that index equals the input.

`CEnum.Arm T t` contains the source values projecting to tag `t`.
`CEnum.split x` retains `x` in its arm. An arm can be empty, as with
the row of `Step Empty`, or contain many values. Only a carrier with
`CEnum.Stored` gets the inverse `valueAt` from indices to whole values.
The attribute certifies the nullary tag. The valid subtype `Closed T`
inherits the same enumeration and is stored when the code has a C type.
The optional Mathlib module provides `ordinalEquiv`, `armEquiv` and
`storedEquiv`. Neither `Open T` nor `CFlags.Set T` receives a closed
enumeration.

## Finite values and canonical integer codes

A [finite enum](../../Silmaril/Prelude/CEnum/Finite/Defs.lean) has a
two-sided inverse of the tag projection and an injective interpretation
of the code as an integer. `variant` and `fromIndex` identify its
values with the declaration ordinals. When `Stored` also holds,
`fromIndex_eq_valueAt` shows that the two reconstructions agree.
These semantic laws require no ABI, layout or byte model.

The following example uses negative Linux error numbers. Declaration
order, table order and numerical order can all differ.

```lean
@[c_enum Int8 (again = -11, ok = 0, interrupted = -4) tags = Kind]
inductive Status where | ok | interrupted | again

example : CEnum.declaredCodes Status = [0, -4, -11] := by decide +kernel
theorem sortedStatus : CEnum.sortedCodes Status = [-11, -4, 0] :=
  CEnum.sortedCodes_eq_of_perm _ (by decide) (by decide +kernel)
example : CEnum.indexInt? Status (-11) = some (2 : Fin 3) := rfl
example : CEnum.decodeInt? Status 245 = none := rfl
example : ValueFamily.Coproduct Status Status.VariantFamily := inferInstance
example : ValueFamily.label? Status.VariantFamily Status.Kind.again = some "again" := rfl
example : (ValueFamily.injectVariant Status.VariantFamily Status.Kind.ok () : Status) =
    Status.ok := rfl
```

`indexInt?` searches for the exact integer, so 245 cannot wrap to
−11. On a representable word it agrees with `index?`.
`sortedCodes` uses Lean's `List.mergeSort`. Its entries are strictly
increasing and comprise exactly the codes with a declaration ordinal.
For concrete proofs, `sortedCodes_eq_of_perm` checks order and a
permutation of the declared codes without reducing the sort in the kernel.

Two finite enums with the same sorted list admit a unique code-preserving
renaming. `rename` decodes the source integer in the destination.
`rename_back` gives its inverse and `rename_unique` characterizes it.
The optional Mathlib module supplies `finiteEquiv`, `codeEquiv` and
`sortedCodes_eq_iff_equiv`. Equality of the lists places no constraint
on declaration order, labels, integer width or byte representation.

## Nominal variant families

The [family bridge](../../Silmaril/Prelude/CEnum/Finite/Family.lean)
is available through `CEnum.Thms`. For a nullary enum `T`,
`T.VariantTag` abbreviates `T` itself. The optional `tags = Kind`
after the table or `flags` changes the abbreviation to `T.Kind`.
Qualified constructor names work in patterns and retain visibility.
`T.VariantFamily` always denotes `CEnum.Variants T`, a value of
`ValueFamily.Descriptor T "enum"`. A different family can reuse
the same tags with different payloads.

The descriptor supplies labels, order and a coproduct with one `Unit`
per tag. `getTag`, `injectVariant`, `CheckTag` and `KnownArm` work
without deriving equality on the user's type. `variant_toFin` relates
tag discovery to `CEnum.variant`. The generated `T.variantLabels`
proves that every tag has a unique label. For hand-written ordinal
tables, `variants_uniqueLabels` requires a proof that names are injective.
Import `CEnum.Reflection.Shape` for agreement with the stored
alternative slots through `ValueFamily.SlotMap`.

A payload declaration gets these names under `T.Tag`. Its source
remains available to `@[c_union]`. `CEnum.Variants (CEnum.Closed T)`
describes valid words even for uninhabited source arms. The
[regressions](../../Silmaril/Prelude/CEnum/Finite/Tests.lean)
include two source names for the same Linux error. That source can
share the canonical tag list but cannot satisfy `Finite`. Open words
and flag collections also receive no closed coproduct.

## Subsets and geometry

A `CEnum.Subset S T` proof identifies the two code types and shows that
each encoded tag of `S` is valid in `T`. Its `.widen` converts tags
without renumbering them. Its `.narrow?` tests membership in the smaller
vocabulary. Inclusions compose, and successive widenings agree with
widening along the composite. Install a local `Coe` using `.widen` when
implicit widening is useful. [The examples](../../Silmaril/Prelude/CEnum/Examples.lean)
build a three-level hierarchy of [SQLite result codes](https://www.sqlite.org/rescode.html).

The tag, valid subtype, open carrier and flag set use the integer's
`CLayout.HasType`. These scalar leaves work with any profile implementing
`ABI.Aligned abi ScalarABI.CScalar`. Import `Silmaril.Prelude.Layout.Defs`
for `layoutOf T` and `layoutIn abi T`. The default is x86-64 System V
unless explicitly overridden. No byte codec is required. A payload-bearing type gets
no geometry from this attribute. A tagged union can use the projected
tag as one member and describe its payload separately.

## Reflecting stored discriminants

Import [`Silmaril.Prelude.CEnum.Reflection.Shape`](../../Silmaril/Prelude/CEnum/Reflection/Shape.lean)
to use `CReflect.shapeOf`, `CTypeLike` and `CTypeLikeIn` on stored tags
and validated integers. The variant index type is the nominal tag.
Each alternative has type `Unit` and zero fields. The enum binding
uses the entire integer tree. `stored_treeOf` and `stored_treeIn`
prove equality under the standard default and explicit C layout providers.
Changing the selected tree can require a new certificate.

Import [`Silmaril.Prelude.CEnum.Reflection.Pointer`](../../Silmaril/Prelude/CEnum/Reflection/Pointer.lean)
for pointer metadata and its agreement with that tree. For example,

```lean
example : (CReflect.shapeOf Step.Tag).variants.toFin Step.Tag.row = (0 : Fin 2) := rfl
example : PointerFree (CEnum.Closed (Step (TypedPtr UInt8))) := inferInstance
example : PointerMeta.Full Step.Tag ScalarABI.CScalar := inferInstance
#check_failure (inferInstance : HasPointerInfo (Step (TypedPtr UInt8)))
```

Only the integer is stored in a tag. Its pointer classification comes
from the code. A missing classification remains `.unknown` even though
all the alternatives have empty field lists. `stored_paths` shows that every
payload path query is empty, including `PointerMeta.unknownPaths`. To check
the code itself, use `pointerInfo` or require `PointerFree`. With the enum bridge's
providers, `stored_full_iff` and `stored_fullIn_iff` characterize
`PointerMeta.Full` and `PointerMeta.FullIn` by agreement of code metadata
with the code tree. Full agreement checks the declared code type
(`PointerMeta.policyOf`) and its selected tree (`PointerMeta.treePolicy`).
If a local override classifies a tag as free using only its integer tree,
`PointerFree` can succeed even when the declared code lacks metadata.
In that case `Full` and `FullIn` fail. With the standard enum providers,
instance search checks the code once. The equivalence proofs cover every
erased alternative without enumerating the constructors. This works for
any aligned ABI, even with an abstract ordinal table. Open words and
bitflag collections inherit just the code metadata.

The enum attribute assigns no storage or pointer classification to a
payload source. A separate `@[c_union]` can describe the stored payload.
`CEnum.variant x` leaves the union's `T.variant` declaration intact.
Two independently declared tables require a proof of agreement.
The [integration tests](../../Silmaril/Prelude/CEnum/Reflection/Tests.lean)
check this for a tagged union with a pointer arm.

## Reusing a tagged union's table

When a union already provides a variant index, code table and certified
partial decoder, `CEnum.ofDecoder` reuses them directly. For example, with
the optional `Silmaril.Prelude.CUnion.Derive` and `Silmaril.Prelude.CUnion.Thms`
modules in scope, the union table can be the only source of numeric codes.

```lean
@[c_union tagged UInt16 [2, 7]]
inductive Cell where
  | number (value : Int64)
  | bytes (count : UInt32) (data : CLayout.Ranked .pointer UInt64)

instance : CEnum Cell :=
  CEnum.ofDecoder Cell.variant Cell.tagValue Cell.tags.index? Cell.tags.index_iff

example (x : Cell) : CEnum.flatten x = Cell.tagValue (Cell.variant x) := rfl
example (x : Cell) : Cell.tags.index? (CEnum.flatten x) = some (Cell.variant x) :=
  CEnum.decode_flatten x
```

Here `CEnum.Tag Cell` is `Fin 2` and `CEnum.Code Cell` is `UInt16`.
The union keeps its aggregate layout. This instance adds no coercions from
the union to an arm index or integer. A bare union has no separate tag
field. To recover an arm from a stored tag, first certify that the byte
reader recovers that integer on every valid image. The table alone gives
no such guarantee.

## Flags

```lean
@[c_enum Int32 (readOnly = 1, readWrite = 2, create = 4, uri = 0x40) flags]
inductive OpenFlag where | readOnly | readWrite | create | uri

def createDb : CFlags.Set OpenFlag := .ofList [OpenFlag.readWrite, OpenFlag.create]
example : createDb.toInt = (6 : Int32) := rfl
```

The `flags` option derives `CFlags` on the closed tag. Each entry must
name one distinct bit. Zero denotes the empty collection. Signed kinds
use the full two's-complement bit pattern, including the sign bit.

* `Set.ofInt` preserves every bit. `Set.ofInt?` rejects unknown bits.
* `.toList` returns the present named flags. Rebuilding from that list
  yields exactly `.known`. List order and repetition do not affect membership.
* `.known` and `.unknown` are disjoint and their union recovers the input.
  Inserting or erasing a named flag leaves `.unknown` unchanged.

For the [SQLite open flags](https://www.sqlite.org/c3ref/c_open_autoproxy.html)
above, `0x10006` contains two named flags and the unlisted `SQLITE_OPEN_FULLMUTEX`
bit. Strict conversion rejects it. Even a word containing only named bits
can violate the separate [sqlite3_open_v2 combination rules](https://www.sqlite.org/c3ref/open.html).

## Optional representations

Import [`Silmaril.Prelude.CEnum.LayoutRep`](../../Silmaril/Prelude/CEnum/LayoutRep.lean)
for `LayoutIso` instances from valid codes to tags, open codes to integers,
and flag sets to integers. These are value isomorphisms. They do not
determine a byte order, a selector or the layout of a payload.

Given a fixed integer model `M`, use `CEnum.tagModel M`, `closedModel M`,
`openModel M` or `flagModel M`. Each keeps the supplied geometry and
uses the integer's validity predicate and mask at the corresponding code.
To use a separately selected layout, reindexing requires proof that the whole
geometry agrees. An existing selector transports along the same map.

Precision transfers from the integer model. For open codes and flag sets
the converse holds because every integer is represented. Marking every
byte does not by itself prove precision or absence of padding. The
[representation tests](../../Silmaril/Prelude/CEnum/LayoutRepTests.lean)
contrast a singleton image with a model that checks only byte count.

## Derivation and verification

Supply one literal for each constructor, in any order, using its full
name relative to the inductive. For `T.a.b`, use `a.b` even if it is
the only constructor ending in `b`. The quoted name `«a.b»` is a
single component, distinct from `a.b`. Generated payload tags retain
these names as `T.Tag.a.b` and `T.Tag.«a.b»`.
Signed and unsigned 8-, 16-, 32- and 64-bit kinds are supported. The
generator checks bounds before integer conversion and rejects aliases,
missing or repeated names, unknown constructors, and conflicting instances.
It checks the entire table before creating a tag or any instances.
The attribute waits for kernel checking and compilation of its generated
declarations so a late error can roll them back together. The enclosing
module can use Lean's default asynchronous elaboration.
It accepts single nonempty inductive types without indices. The kernel
checks the round trip on each constructor and the one-bit law for flags.
The reverse decode law follows from list search for all inputs.

See the [interfaces](../../Silmaril/Prelude/CEnum/Defs.lean),
[flags](../../Silmaril/Prelude/CEnum/Flags.lean),
[laws](../../Silmaril/Prelude/CEnum/Thms.lean) and
[rejection tests](../../Silmaril/Prelude/CEnum/Diagnostics.lean).
From the project root with the pinned toolchain, run

```bash
set -e
lake build --wfail +Silmaril.Prelude.CEnum.Axioms +Silmaril.Elf.CAbi.Header.EnumTests
lake env leanchecker --fresh Silmaril.Prelude.CEnum.Axioms
lake env leanchecker --fresh Silmaril.Elf.CAbi.Header.EnumTests
```
