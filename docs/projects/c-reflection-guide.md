# Reflecting C declarations

Use [object layout](object-layout.md) for sizes, alignments and storage trees.
Reflection adds typed indices for source declarations. Start with the smallest
provider that answers your question. Imports below are relative to `Silmaril.`.

For typed projections, reconstruction and logical alternatives, see
[Reading and rebuilding reflected values](value-family-guide.md).

## Choose a provider

| Declaration | Import |
| --- | --- |
| [SQLite internals and public types](formats/sqlite-abi.md) · [extension tables](formats/sqlite-extension-abi.md) | `Formats.Sqlite.ABI.Reflection.Thms` · `Formats.Sqlite.ExtensionABI.Reflection.Thms` |
| [ELF and SQLite file headers](formats/header-reflection.md) | `Elf.CAbi.Header.Reflect.Pointers` · `Formats.Sqlite.File.Header.Reflect.Pointers` |
| [glibc and Linux](formats/libc-reflection.md) | `Prelude.LibC.Reflection.Thms` |
| [Native zlib](zlib-native.md) | `Formats.Compression.Zlib.Native.Defs` |
| [gzip and ZIP](formats/archive-wire.md) · [tar](formats/tar.md) | `Formats.Compression.Gzip.Wire.Defs` · `Formats.Zip.Defs` · `Formats.Tar.Wire.Defs` |

The [typed geometry guide](c-reflection.md) explains `CReflect` and its
[projection laws](../../Silmaril/Prelude/CReflect/Thms.lean). Use `shapeOf T`
for variants and fields. Each has a count and inverse maps between its index
and `Fin count`. Names can repeat. A record has one semantic variant even
when a nested union gives its storage several [DNF alternatives](layout-families.md).

`bindingOf T` uses the declaration's default, ordinarily Linux x86-64 System V.
`bindingIn abi T` resolves nested fields under that ABI. Packing weakens
alignment along the path. `CTypeLike T ι` and `CTypeLikeIn abi T ι` also
certify agreement with the captured child providers, including leaf IDs and
nested geometry. Tree comparisons ignore display labels. The binding checks
immediate member labels when present.

## Check a field against your own ABI provider

`CTypeLikeIn.agrees` proves agreement with the dictionaries captured by the
declaration. A local instance can describe `UInt64` as one byte and still
satisfy that claim. Build your own `Provider.explicit` in the consuming
module. Pin its tree, check the slot's Lean type and require `matches` on
the projected node. Use the intrinsic node here, even for a packed member.

```lean
module
import Silmaril.Prelude.CReflect.Thms
import Silmaril.Prelude.LibC.Reflection.Thms

open Silmaril CReflect ScalarABI
open LibC.Linux (FutexWaitv)

abbrev sysv := Target.x86_64SysV
def expected : Provider UInt64 CScalar (.explicit sysv) := .explicit sysv

example : expected.tree = .leaf .unsignedLongLong ⟨8, 8, by decide⟩ := rfl

example :
    let v := (0 : Fin 1)
    let i := FutexWaitv.field.uaddr
    ((shapeOf FutexWaitv).fields v).type i = UInt64 ∧
    expected.matches ((bindingIn sysv FutexWaitv).field v i).node :=
  ⟨rfl, rfl⟩

example (node : LayoutTree.Tree CScalar) (one : node.layout.size = 1) :
    ¬ expected.matches node := by
  intro h
  have eight : node.layout.size = 8 := congrArg (·.size) h.layout_eq
  exact (by decide : 1 ≠ 8) (one.symm.trans eight)
```

The first check fixes the leaf ID, size and alignment even if imports change
instance selection. The [consumer test](../../tests/formats/c-reflection/ReflectImports.lean)
rejects a one-byte declaration with that same leaf ID. To check every field,
require the match for each variant and field index. Check stored tags and
independently typed union arms separately when your application uses them.

## SQLite in memory and on disk

Select the [release and build flags](formats/sqlite-abi.md) before choosing
the ABI. In stock 3.53.4 and 3.54.1 the fourth arm of `VdbeOp.p4` has the
same offset but a different pointer type. The [database file](databases/sqlite-file-format.md)
has a separate 100-byte header. Its page size occupies two big-endian octets
at offset 16. The encoded value 1 denotes 65,536 bytes.

```lean
module
import Silmaril.Formats.Sqlite.ABI.Reflection.Defs
import Silmaril.Formats.Sqlite.File.Header.Reflect.Pointers
import Silmaril.Prelude.CReflect.Projection

open Silmaril SqliteABI CReflect
open Formats.Sqlite.File.Header (Raw)

example : (shapeOf V35304.P4).variants.type ⟨3, by decide⟩ = Object (Atom.ptr "i64 *") := rfl
example : (shapeOf V35401.P4).variants.type ⟨3, by decide⟩ = Object (Atom.ptr "FuncDef *") := rfl
example : Raw.Field.slots.type .pageSize = Vector UInt8 2 := rfl
example : ((bindingOf Raw).field (0 : Fin 1) Raw.Field.pageSize).offset = 16 := by decide +kernel
example : PointerFree Raw := pointerFree Raw
```

The complete [extension table](formats/sqlite-extension-abi.md) has its own
`Formats.Sqlite.ExtensionABI.Reflection.Defs` import. It leaves the header's
opaque handle incomplete. A flexible C array has zero elements in the base
object. Use `Member.payloadInfo count` once you know the allocated count.
A flexible array of pointers is free only when that count is zero.

For a [record snapshot](databases/sqlite-record-images.md), pass the complete
assembled record payload to `Snapshot.read? Record.Wire.record? bytes` in
`Silmaril.Formats.Sqlite`. Include the record header and column bodies.
Exclude cell framing, the rowid and overflow pointers. The snapshot retains
the accepted bytes. `Record.Parsed` exposes the visible source and
`Record.Column` only its payload.

For [checked images](formats/sqlite-page-images.md),
[B-tree pages](../../Silmaril/Formats/Sqlite/BTree/Wire/Blob/Thms.lean) and
[WAL frames](../../Silmaril/Formats/Sqlite/Wal/Wire/Blob/Thms.lean),
use the file readers. `WireBytes.decode? n reader bytes` checks the exact
length before invoking the reader.

For [compact leaf cells and page windows](databases/sqlite-page-views.md),
`TableLeaf.Cell.payloadView` gives the stored payload and `c.record?`
checks it. The compact cell omits the original framing bytes. To assemble
a spilled cell, import `Formats.Sqlite.BTree.Wire.Blob.Overflow`.

The [page suite](../../Silmaril/Formats/Sqlite/BTree/Wire/Blob/RowChecks.lean)
reads rowid 5 from the [stock database](../../Silmaril/Formats/Sqlite/Integrity/Overflow/data/README.md).
`BTree.Wire.Local.payloadAt? image 11 0 986` reads cell 0 with a 986-byte
budget. Page 11 holds 39 payload bytes. Pages 9 and 10 supply the rest. Both snapshots
retain the entire 986-byte record. The stored row has NULL in the rowid alias
column and 982 bytes of text.

## Deriving and inspecting declarations

The [fixture](../../tests/formats/c-reflection/ReflectFixture.lean) privately
imports the [struct](byte-struct-derive.md), [union](formats/c-union.md) and
[enum](c-enum.md) generators. Its [consumer](../../tests/formats/c-reflection/ReflectImports.lean)
uses the exported declarations.

- `T.reflectedFields T.field.name` supplies the field type and getter. Proof
  fields are erased.
- `T.reflectedArms` uses `T.variant` to split and reconstruct constructors.
  A fieldless arm uses `Unit`, a unary arm the field itself, and larger arms
  right-associated products. A tagged layout stores a separate discriminant.
- `CEnum.variant x` gives a declaration ordinal. `CEnum.codeAt T i` gives
  its integer code. For payload-bearing enums, `T.Tag` and `CEnum.Closed T`
  describe the stored discriminant. Import `Prelude.CEnum.Reflection.Pointer`
  for its shape and pointer metadata. Erasure cannot recover a source payload.

## Pointer queries

See the [pointer metadata guide](pointer-metadata.md). Import
`Prelude.PointerMeta.Shape`. For variant `v`, `PointerMeta.direct T v`
lists pointer slots. `indirect` lists fields containing pointers by value.
`either` combines both in declaration order. `unknown` lists unresolved
fields. `classifiedPaths T` lists pointer-bearing stored fields across variants.
These positions stop at immediate fields. For a nested record, query its
type for the next level. Tags and nominal union arms have separate metadata.
A known pointer can coexist with unknown fields. An empty `either`
list alone cannot establish freedom. Use `pointerFree? T` for optional evidence
or require `[PointerFree T]` and extract `PointerFree.free T`.

A fresh `Child` lookup on a projected field type can fall back to
`.unknown` if instance search cannot reduce the projection. Read
`Children.child` for the selected evidence or `Overrides.info` for its
effective classification. For SQLite, `(membersOf code).field i` in
`SqliteABI.Reflection` carries `.pointers` and `.pointer?` even at a
dynamic index.

```lean
module
import Silmaril.Prelude.LibC.Reflection.Thms

open Silmaril CReflect LibC

example : (StructLike.fields Msghdr).type Msghdr.field.msg_iov = TypedPtr Iovec := rfl
example : (PointerMeta.Children.child (T := Msghdr) (0 : Fin 1)
    Msghdr.field.msg_iov).info = .direct := rfl
```

Import `Prelude.PointerMeta.Full` for `PointerMeta.Full T ι` and
`FullIn abi T ι`. These check storage policy and root and child classifications
against the selected geometry, including the declared types of stored tags
and independently laid-out union arms. Agreement can include unknowns.
Require both `Full` (or `FullIn`) and `PointerFree` to establish freedom
for the selected storage. `Full` checks the immediate providers. Require
the child's own `Full` separately to validate its internal classifications.
Lean can infer reducible checks automatically. The
[format consumer](../../tests/formats/c-reflection/ReflectFormats.lean) contrasts
the pointer-free 10-byte gzip prefix with native zlib's 80-byte `gz_header`,
which stores pointers to optional data on Linux x86-64.

[Typed pointers](typed-pointers.md) separate declaration metadata from numeric
addresses. `PointerDecl.target? P` and `PointerDecl.nullable? P` can be unknown.
`TypedPtr T` uses a phantom target and a `UInt64` address. `NonNull` excludes
zero. `PointerIn abi P` checks the carrier width and pointer slot geometry.
On i386 the slot is four bytes, so use `TypedPtr T UInt32`. None of these
queries dereferences a target or proves memory safety, ownership or lifetime.

## Run the checks

```sh
tests/formats/c-reflection/check.sh --lean
RUSTUP_TOOLCHAIN=1.100.1 tests/formats/c-reflection/check.sh --pinned
```

The Lean check builds with warnings as errors, audits the fixture and consumers
and replays them over their imports. It also builds and audits the
[page, overflow and WAL checks](../../Silmaril/Formats/Sqlite/File/Image/Blob/Axioms.lean).
The pinned check replays the consumer import
closure in a fresh kernel and runs the [compiler probes](object-layout.md)
and the [Linux](formats/libc-reflection.md), [header](formats/header-reflection.md),
[tar](formats/tar.md), [zlib](zlib-native.md), [ZIP and gzip](formats/archive-wire.md) and
[SQLite row](../../tests/formats/sqlite-record-images/check.py) probes.
The [archive runner](../../scripts/archive-wire/check.sh) checks reflection
and the ZIP64 entry count boundary. Set `ARCHIVE_BSDTAR=1` to regenerate
the libarchive fixture with bsdtar 3.7.4. The tar and zlib runners accept
`TAR_FIXTURES_DIR` and `ZLIB_ARCHIVE_DIR` for cached, hash-checked inputs.
Native tests require Linux x86-64, GCC, Clang, GNU tar, Python with SQLite
and libclang bindings, the SQLite development library, Docker and network
access. Cross-target layout checks do not execute foreign binaries.
