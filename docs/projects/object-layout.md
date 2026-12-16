# Object layout without a codec

Import [Layout.Defs](../../Silmaril/Prelude/Layout/Defs.lean) for executable
geometry. `Silmaril.Layout` is the existing
[placement field](../../Silmaril/Prelude/OffsetSet/Placement/Defs.lean).
Its byte size can be zero. Its byte alignment is positive. Neither establishes
a byte encoding, a valid C declaration or a safe cast.

## Where to start

For typed field and variant indices, pointer queries and their connection to
selected storage, see [Reflecting C declarations](c-reflection-guide.md).

Prefix each import below with `Silmaril.`.

| Task | Import |
| --- | --- |
| [SQLite header and versioned internals](formats/sqlite-abi.md) · [extension table](formats/sqlite-extension-abi.md) | `Formats.Sqlite.ABI.Layout.Thms` · `Formats.Sqlite.ExtensionABI.Thms` |
| [glibc declarations](formats/libc-layout.md) · [checked Rust allocations](formats/rust-layout.md) | `Prelude.LibC.Thms` · `Prelude.RustLayout.Thms` |
| [C records](formats/c-layout.md) · [named trees and paths](layout-trees.md) | `Prelude.CLayout.Thms` · `Prelude.LayoutTree.Thms` |
| Derive [structs](byte-struct-derive.md), [unions](formats/c-union.md) or [integer tags and flags](c-enum.md) | `Prelude.ByteStruct.Derive` · `Prelude.CUnion.Derive` · `Prelude.CEnum.Derive` |
| [Bounded layout families and tree projections](layout-families.md) | `Prelude.LayoutTree.Normal.Family` |
| [Type families](type-families.md) · [aligned locations](located-layout.md) | `Prelude.TypeFamily.Thms` · `Prelude.LocatedLayout.Thms` |

For valid images and padding, see [byte representations](layout-representations.md),
[union discriminators](formats/c-union-rep.md) and [shared images](layout-pun.md).
Use [`Prelude.CUnion.Bridge.Derive`](formats/c-union-bridge.md) to connect
a derived union to explicit byte policies.

## Choose the query

| Input | Provider | Query |
| --- | --- | --- |
| Descriptor value | `LayoutLike α` | `LayoutLike.layout x` or `(x : Layout)` |
| Lean type | `HasLayout T` | `layoutOf T` |
| Profile and Lean type | `HasLayoutIn abi T` | `layoutIn abi T` |
| Profile and type code | `ABI.Aligned abi ι` | `ABI.field abi code` |
| Possibly incomplete type | `HasPartialLayout T` or `HasPartialLayoutIn abi T` | `partialLayoutOf T` or `partialLayoutIn abi T` |
| Possibly missing type code | `ABI.PartialLayout abi ι` | `ABI.lookupLayout abi code` |

`LayoutLike.size`, `.align` and `.alignment` project a size, a natural
alignment and an `Alignment` respectively. Values of the same descriptor type
can describe different objects. For a byte count alone, use `Size` and
`SizeLike.size`, or `HasSize T` and `HasSizeIn abi T` with `byteSizeOf` and
`byteSizeIn`. Layouts supply sizes by default. A size alone supplies no alignment.

`CLayout.HasType T` gives a low-priority `HasLayoutIn abi T` for any
`ABI.Aligned abi ScalarABI.CScalar`. Without a custom `HasLayout T`, the
default is x86-64 Linux System V, independent of the host. A custom default
also governs derived size and partial default queries. It does not supply
explicit profile instances.

```lean
module
import Silmaril.Prelude.Layout.Defs

open Silmaril

abbrev CLong := CLayout.Ranked .long Int64

example : (layoutOf CLong).toPair = (8, 8) := rfl
example : (layoutIn ScalarABI.Target.win64 CLong).toPair = (4, 4) := rfl
```

## Follow a SQLite member

`treeOf T` uses the type's default. `treeIn abi T` resolves nested leaves
under a [scalar table](formats/scalar-abis.md), [compiler profile](formats/target-triples.md)
or custom ABI. This keeps the declaration fixed. Select the release and flags separately.

```lean
module
import Silmaril.Formats.Sqlite.ABI.Layout.Thms
import Silmaril.Formats.Sqlite.ABI.Layout.Normal
open Silmaril SqliteABI

example (s : PublicStruct) :
    (conjOf (Stable.Struct s)).general = (treeOf (Stable.Struct s)).general :=
  conjOf_general _

example : ((treeOf V35401.VdbeOp).leafAt? [6, 3]).map (fun x => (x.id, x.offset)) =
    some (.ptr "FuncDef *", 16) := by decide +kernel
example : (layoutIn ScalarABI.Target.i386SysV (Stable.Pointer .stmt)).size = 4 := rfl
```

The zero-based path selects `VdbeOp.p4.pFunc` in stock 3.54.1. In 3.53.4
it selects `pI64` at the same offset. Neither lookup reads the active tag.
`Stable.Opaque .apiRoutines` stays incomplete when the extension header
supplies `ExtensionABI.V35401.sqlite3_api_routines`.

`conjOf` and `conjIn` require evidence that the tree has no unions.
`@[c_struct]` generates this evidence for shapes it can verify, including
nested structs. SQLite provides it for public structs and selected internals.
Import `Silmaril.Formats.Sqlite.ExtensionABI.Normal` for extension slots and
tables. Use `dnfOf` or `dnfIn` for alternatives such as `V35401.VdbeOp`.

## Character compatibility

C plain `char` occupies one byte. [`Prelude.Niche.Layout`](formats/fixed-width-niches.md)
gives Lean `Char` four-byte geometry on the native tables, like Rust `char`.
In [`Prelude.Unicode.Thms`](formats/unicode-framing.md), `Blob.bytes c` for a
`Char` now emits the Unicode scalar as a little-endian UInt32. To preserve
earlier UTF-8 bytes, use `Blob.bytes (Blob.UTF8.mk c)` or
`Blob.bytes (cs.map Blob.UTF8.mk)`. `String` still uses UTF-8.

## Type codes and placement

A function `ι → Layout` is a total profile. `ABI.layouts abi ids` returns
ordered `List Layout` input for `OffsetSet.Placement.place`. Retain labels
with [ABI.natural](layout-abi.md). Nested C descriptions expose validated
descendants through `Ty.innerStorage`. `Record.fieldStorage` compares direct
widths and descendant layouts, allowing direct members to move. For an old
consumer that needs raw pairs, map `OffsetSet.Placement.Field.toPair` over
the descendants.

A function `ι → Layout.Result` is a partial profile.
`ABI.lookupLayouts` preserves order on success and returns the first error on
failure. Partial queries prefer a dedicated partial instance. For a given
profile, the fallback lifts its total instance to success. A default partial
type query first tries the total default, then the partial x86-64 System V
provider. Independently overridden partial and total instances need not agree.
The total-lookup law applies to the fallback instance. Use `.opaque` for
a known incomplete declaration and `.unknown` for an absent ID. A pointer
can have complete geometry even when its pointee is opaque.
`Layout.ofPair` returns `.invalidAlignment` for zero alignment.
`OffsetSet.Placement.fields?` and `place?` still validate raw lists.

A checked [Rust allocation](formats/rust-layout.md) is also a `LayoutLike`
descriptor. `RustLayout.sequence?` validates a list of layouts against the
target and returns the checked aggregate and the ordinary placement rows.

## Alignment and storage requirements

[Alignment](../../Silmaril/Prelude/Layout/Alignment/Thms.lean) orders
requirements by divisibility. Alignments 3 and 4 are incomparable and their
join is 12. `Alignment2.mk k` denotes `2 ^ k` bytes. `Alignment2.ofNat? n`
checks a byte count. The exponent order agrees with divisibility.
`AlignedNat.ofNat?` checks an offset, `roundUp` finds the least aligned
offset at or above it, and `weaken` preserves its value. Arithmetic is
unbounded. For array stride guarantees see the [C layout laws](formats/c-layout.md).

Import [Layout.Refinement.Thms](../../Silmaril/Prelude/Layout/Refinement/Thms.lean)
for the category of storage requirements. An arrow `a ⟶ b` exists exactly
when `b` refines `a`. Every region with enough capacity and a suitable start
for `b` then meets `a`. This determines neither field offsets nor stride.

In `Layout.Institution`, a sentence requests storage for one ID. A partial
table satisfies it if lookup succeeds and the layout refines the request.
Translating the ID forward gives the same answer as restricting the table
along the translation. The identity, composition and satisfaction laws
formalize this instance of the [Goguen–Burstall satisfaction condition](../../references.bib#L80).
The interface is independent of a general institution framework.

A second category tracks information in partial models. Bundle a model as
`Layout.Institution.Table ι` or use `Table.ofABI`. An arrow from an earlier
table to a later one preserves **every successful lookup exactly**. An error
can change or become a success. This is a preorder because distinct errors
can extend each other. `Table.reductFunctor` restricts both tables and arrows
along an ID map. `Table.satisfies_of_hom` proves that a satisfied request
remains satisfied when more entries become known.

## Verify

On Linux x86-64, run the [local checks](../../tests/formats/object-layout/check.sh)
from the repository root with [pinned Lean](../../lean-toolchain), GCC, Clang and Python 3.
Both modes build topic axiom audits with `--wfail`, compile the
[fixture](../../tests/formats/object-layout/LayoutFixture.lean) and
[consumer](../../tests/formats/object-layout/LayoutImports.lean)
with warnings as errors and replay both over compiled imports.

```bash
# C fixtures and checked-in SQLite 3.54.1, without Docker or SQLite downloads
tests/formats/object-layout/check.sh --quick

# C and union fixtures, Rust, glibc, and five SQLite core and extension releases
RUSTUP_TOOLCHAIN=1.100.1 tests/formats/object-layout/check.sh --pinned
```

The second command needs the [Rust targets](formats/rust-layout.md#compiler-comparison),
curl, unzip, network access and Docker. SQLite and glibc use pinned compiler
images. The other probes use local tools. Agreement covers the tested sources and flags.

### Replay the geometry modules

The [examples](../../Silmaril/Prelude/Layout/Examples.lean) query a nested
struct and union from the [native compiler fixtures](formats/c-layout.md)
across three profiles and check a custom default and an incomplete handle.

```bash
lake build --wfail +Silmaril.Prelude.Layout.Axioms \
  +Silmaril.Prelude.ByteStruct.Axioms +Silmaril.Prelude.ByteStruct.Diagnostics \
  +Silmaril.Prelude.RustLayout.Axioms +Silmaril.Prelude.CLayout.Axioms
tests/formats/c-layout/check.sh
for m in Silmaril.Prelude.Layout.{Alignment.Defs,Alignment.Thms,Defs,Thms,Refinement.Defs,Refinement.Thms,Examples,Axioms} \
  Silmaril.Prelude.ByteStruct.Defs Silmaril.Prelude.RustLayout.{Defs,Thms,Examples}; do
  SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit 1
done
```

Kernel replay checks each named module over its compiled imports. The compiler
probe compares the fixture geometry with GCC and Clang on selected targets.
