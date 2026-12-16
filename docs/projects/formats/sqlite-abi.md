# SQLite C object layouts

The default catalogue describes [SQLite 3.54.1](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip)
in the [default library build](../../../corpus/sqlite/package.toml) on Linux x86-64
System V (LP64). It is independent of SQL storage classes and the on-disk format.

See the [extension table](sqlite-extension-abi.md) for `sqlite3ext.h` and
[object layouts](../object-layout.md#verify) to check both headers together.

## Choose a declaration

Import `Silmaril.Formats.Sqlite.ABI.Defs` and open `Silmaril.SqliteABI`.
The [declarations](../../../Silmaril/Formats/Sqlite/ABI/Declarations/Defs.lean)
expand scalar typedefs to C ranks and retain pointer types and callback signatures.

| Code | What it describes |
| --- | --- |
| `Alias.int64` | `sqlite3_int64`, a signed `long long` in this build |
| `Handle.stmt.pointer` | `sqlite3_stmt *`. There is no size instance for `Handle` itself. |
| `Aggregate.header .indexInfo` | A complete public struct from `sqlite3.h` |
| `Aggregate.internal .value` | The private definition of `sqlite3_value`, also called `Mem` |
| `Aggregate.union .memValue` | The union stored by value in `Mem.u` |

`Silmaril.ABI.layout sysv code` returns size and alignment in bytes.
An aggregate's `layout sysv` includes indexed C members and offsets.
`(Aggregate.internal .vdbeOp).offset? sysv "p4"` returns `some 16`.
All arms of `p4union` start there. Unknown field names return `none`.
The [typed example](../../../Silmaril/Formats/Sqlite/ABI/Examples.lean)
builds `sqlite3_index_constraint` from `CLayout.HasType` fields and proves
its complete layout agrees with `Aggregate.header .indexConstraint`.

For versioned callbacks use `MethodTable.ioMethods.offset? sysv 2 "xFetch"`.
It returns `none` until version 3, then `some 136`. The same API covers
`.vfs` and `.vtabModule`. Raw aggregate offsets describe the full declaration
regardless of a live object's `iVersion`. Check pointer validity separately.

## Ask for geometry by type

Import [ABI.Layout.Defs](../../../Silmaril/Formats/Sqlite/ABI/Layout/Defs.lean)
or [ABI.Layout.Thms](../../../Silmaril/Formats/Sqlite/ABI/Layout/Thms.lean)
and open `Silmaril SqliteABI`. `Object code` is an empty Lean type indexing
a declaration. No object, codec, pointer dereference or live database is needed.

```lean
module
import Silmaril.Formats.Sqlite.ABI.Layout.Thms
meta import Silmaril.Formats.Sqlite.ABI.Layout.Defs
meta import Silmaril.Prelude.LayoutTree.Traversal.Defs
open Silmaril SqliteABI

#eval (layoutOf (Stable.Struct .indexInfo)).toPair         -- (96, 8)
#eval (layoutIn ScalarABI.Target.i386SysV (Stable.Pointer .stmt)).size -- 4
#check treeOf (Stable.Typedef .callback)                   -- LayoutTree.Tree Atom
#check treeIn (forTarget Target.gcc64) (V35401.Struct .value)
#eval ((treeOf V35401.VdbeOp).leafAt? [6, 3]).map (·.offset) -- some 16
#eval partialLayoutOf (Stable.Opaque .value)               -- .error .opaque
#eval (layoutOf (Object (Member.flex Handle.value.pointer))).toPair -- (0, 8)
```

Use `LayoutLike.layout code` for the default geometry of a complete code.
`Object` accepts any `Atom`, `Alias`, `Member`, `Aggregate`, `PublicStruct`,
`InternalStruct`, `InternalUnion`, `MethodTable`, `V35103.Variant` or `V35300.Variant`.
`Object h` for a header `Handle` supports only partial queries.
`LookupLayoutTree.tree? (Stable.Opaque h)` returns `none`.

A record tree has a C name around an unpacked struct or union, with a named
child at each declaration index. A typedef keeps its own name around the
underlying atom. Leaves retain their rank, pointer spelling or callback
signature even when the profile maps them to identical storage. Flexible
tails use count zero. The original `Member` code distinguishes a flexible
tail from a fixed zero-length array.

`Object.default_tree` and `Object.default_layout` identify the default
instances with `sysv`. Pass a SQLite profile, a scalar table, a compiler
scalar profile or any ABI aligned on `Atom` to `treeIn` and `layoutIn`.
The [examples](../../../Silmaril/Formats/Sqlite/ABI/Layout/Examples.lean)
override callback storage and widen a pointer inside a nested union.
`Aggregate.placement_eq` equates the placement of inferred children with
the entire C layout. `Aggregate.treeIn_id` recovers the original C declaration
with its SQLite leaf identities. `Aggregate.leafAt?_bound` proves that any
successful indexed lookup preserves the path and fits inside the C object.
`Aggregate.embedded_bound` and
`InternalUnion.arm_offset` show that all arms fit at their common offset.

For [conjunctions and alternatives](../layout-families.md#tree-projections),
import `Silmaril.Formats.Sqlite.ABI.Layout.Normal`. Use `conjOf V35401.Backup`
for a product and `dnfOf V35401.VdbeOp` for the choices in its nested union.

## Release boundaries

The [type indices and build metadata](../../../Silmaril/Formats/Sqlite/ABI/Object/Defs.lean)
record version strings, version numbers, source IDs and defines. `Stable`
re-exports the catalogued `sqlite3.h` object declarations shared by the
five checked stock releases. This includes all 23 public records (196
members), 12 incomplete handle tags and 10 typedefs. The
`sqlite3_api_routines` tag remains opaque here. The complete
`sqlite3ext.h` table, other public APIs, other releases and other build
flags are outside this stability claim. In particular, it does not extend
back to the [3.46.1 FTS5 tables](https://sqlite.org/2024/sqlite-amalgamation-3460100.zip)
or to every intervening release. The
[extension table](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L143004)
grew from 277 slots in 3.53.4 to 279 in 3.54.1.

`V35401` re-exports the original internal declarations, which remain
available by their unqualified names. Each release namespace exposes
`Backup`, `P4`, `VdbeOp` and the original constructor names under
`InternalStruct` and `InternalUnion`. For example,
`Object V35103.InternalStruct.value` is the same type as
`Object V35401.InternalStruct.value`. Re-exports are per declaration.
`V35004` shares the selected 3.51.3 internals and keeps its own build record.
`V35304.Backup` reuses the 3.54.1 record while `V35304.VdbeOp` reuses
the 3.53.0 instruction and union. The
[instance equalities](../../../Silmaril/Formats/Sqlite/ABI/Layout/Thms.lean)
apply to the default and arbitrary explicit ABIs.

| Release namespace | Backup size | `nRemaining` offset | `nPagecount` offset | `p4` arms | `pIdx` | `pI64` and `pReal` |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| `V35004` (3.50.4) | 72 | 52 | 56 | 15 | absent | present |
| `V35103` (3.51.3) | 72 | 52 | 56 | 15 | absent | present |
| `V35300` (3.53.0) | 72 | 52 | 56 | 16 | present | present |
| `V35304` (3.53.4) | 80 | 60 | 64 | 16 | present | present |
| `V35401` (3.54.1) | 80 | 60 | 64 | 14 | present | absent |

Sizes and offsets are bytes on the stock target. In the larger backup
record, `char *zDestDb` at byte 8 moves `pDest` to byte 16. Every
`p4union` occupies 8 bytes and every `VdbeOp` occupies 24. Path
`[6, 3]` follows `p4` to `i64 *pI64` in 3.53.4 and to `FuncDef *pFunc`
in 3.54.1. The latter also lacks `double *pReal`. Choose the release
before interpreting a path.

### P4 tag meanings

The [private `p4type` macros](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L17727-L17828)
also change independently of size. Both compilers check the following source
constants. The Lean trees describe geometry and alternatives. They do not
decode a tag, select the active arm or specify opcode behavior.

| Stock releases | −13 | −14 |
| --- | --- | --- |
| 3.50.4, 3.51.3 | `P4_INT64` | `P4_INTARRAY` |
| 3.53.0, 3.53.4 | `P4_REAL` | `P4_INT64` |
| 3.54.1 | `P4_INTARRAY` | `P4_FUNCCTX` |

## Reflect typed fields and pointer occurrences

Import [ABI.Reflection.Thms](../../../Silmaril/Formats/Sqlite/ABI/Reflection/Thms.lean)
for the public and selected internal declarations. The optional
[extension adapter](../../../Silmaril/Formats/Sqlite/ExtensionABI/Reflection/Thms.lean)
uses the same interface for each complete `sqlite3ext.h` table.
Neither import completes a `sqlite3.h` handle.

```lean
module
import Silmaril.Formats.Sqlite.ABI.Reflection.Thms

open Silmaril Silmaril.SqliteABI Silmaril.SqliteABI.Reflection

example : ((membersOf PublicStruct.indexInfo).field? "aConstraint").bind Field.pointee? =
    some (.publicStruct .indexConstraint) := by decide +kernel
example : ((membersOf V35304.InternalStruct.vdbeOp).field ⟨6, by decide⟩).type =
    V35304.P4 := rfl
example : (membersOf V35401.InternalUnion.p4).index? "pI64" = none := by decide +kernel
example : PointerFree (Stable.Struct .snapshot) := inferInstance
example : PointerMeta.FullIn ScalarABI.Target.i386SysV V35304.VdbeOp Atom := inferInstance
```

`membersOf code` gives the source names and typed fields in declaration
order. `index?` returns a bounded position. At a dynamic position, use
`field.provider abi` to recover that type's layout and tree, and
`field.pointer?` for its optional `PointerDecl`. The ordinary
`CReflect.shapeOf`, `bindingOf` and `bindingIn` queries work on `Object code`.
Each struct has one variant. Each union arm has one field of the arm's own
type and starts at offset zero. An instruction has one source variant even
when its embedded p4 union expands into several alternatives in the flattened
tree. `Slots.equivFin` gives the index equivalence.

The [provider contract](../../../Silmaril/Formats/Sqlite/ABI/Reflection/Fields/Defs.lean)
requires reconstruction of the entire named tree for every interpretation of
the leaves. `CTypeLike` and `CTypeLikeIn` carry the selected field and arm
providers. `default_binding` identifies the default with `sysv`.
`aggregate_placement` identifies the full layout, including offsets, with the
existing C geometry. `PointerMeta.Full` and `FullIn` certify agreement with
the selected providers. Both the declared and tree policies use payloads
without a stored tag. For each union arm, the proof checks its own pointer
classification against the arm provider and its nested classification against
the one-field summary. `PointerMeta.nominal?` returns `none` for the sole
struct variant and `some info` for every union arm. A stored pointer in
either the arm or its field contributes to the enclosing union's summary.
Disagreement prevents certification even if the field paths alone are empty.
The [examples](../../../Silmaril/Formats/Sqlite/ABI/Reflection/Examples.lean)
include a change to the storage of `i64 *` that moves the embedded p4 in
3.53.4 but leaves 3.54.1 unchanged.

### Pointer queries

For the sole variant of `Mem`, `PointerMeta.direct` selects `z`, `db`,
`zMalloc` and `xDel`. `indirect` selects the embedded union `u`, which
can contain a pointer. `either` includes both groups in source order.
`directPaths` preserves the variant index even when arms overlap.
These queries inspect storage by value. They never follow an address.

An opaque type has unknown contents. Its pointer is direct. Symbolic types
have no runtime pointer value or nullability assertion. A callback targets
`FunctionType` indexed by the full function pointer signature. A data
pointer retains qualifiers in its atom and identifies the unqualified target.
`Mem *` and `FuncDef *` use their shared internal declarations.
`sqlite3_value *` uses the opaque header identity, and `sqlite3_value **`
targets that pointer. `ForeignType` names declarations outside the catalogue
without assuming their layouts. An unregistered pointer spelling is direct
with no known target. `aggregate_targets`, `v35103_targets` and
`v35300_targets` prove that every direct field in the catalogue has a
target. These checks do not parse arbitrary C declarators.

`Member.payloadInfo count` classifies a flexible member with a caller-supplied
element count. At zero it agrees with the base layout. At a positive count
it reports the nested element classification. Both `sqlite3_context.argv`
and `HiddenIndexInfo.aRhs` contain `sqlite3_value *` elements.
`Member.valueTail_free_iff` proves that these tails are pointer-free exactly
at zero. No allocation size is inferred from a pointer or a record header.

## Reuse and verification

For another leaf vocabulary use `Profile A ι` with `abi : A`,
`idOf : Atom → ι` and `Silmaril.ABI.Aligned abi ι`. The map can distinguish
object pointers from callbacks. `sysv` gives both pointer storage.
`r.record idOf` is an unpacked `CLayout.Record` with nested unions and
arrays. [Theorems](../../../Silmaril/Formats/Sqlite/ABI/Thms.lean) identify the
C type's storage, recover each member, and transport the entire layout when
leaf storage agrees. [Aggregate.sysv_layout](../../../Silmaril/Formats/Sqlite/ABI/Stock/Thms.lean)
proves the size, alignment and ordered offsets for all 35 aggregates.

The optional [target adapter](../../../Silmaril/Formats/Sqlite/ABI/Target/Thms.lean)
forwards `HasTarget` from the underlying ABI. Use `forTarget t` to retain the
compiler family and triple. `Aggregate.target_layout` proves equality with
the compiler-neutral `sysv` when `t.scalar = .x86_64SysV`. This covers both
pinned compilers, including Clang’s `x86_64-pc-linux-gnu` spelling.

Run from the repository root with the pinned Lean toolchain.

```sh
lake build --wfail +Silmaril.Formats.Sqlite.ABI.Axioms
scripts/check-sqlite-abi.sh --demo
lake env leanchecker --fresh Silmaril.Formats.Sqlite.ABI.Axioms
scripts/check-sqlite-abi.sh --pinned
for v in 3.50.4 3.51.3 3.53.0 3.53.4; do
  scripts/check-sqlite-abi.sh --version "$v" --pinned
done
```

The [probe](../../../scripts/check-sqlite-abi.sh) checks both source hashes,
then emits C assertions from the inferred Lean trees. Separate translation units include the
[header](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h)
and [amalgamation](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c).
It checks sizes, alignments, offsets, type compatibility and incomplete tags.
For earlier versions it downloads the official amalgamation with curl and
verifies the archive SHA-256 before extraction with unzip. `--previous`
continues to select 3.53.0.

| Release | Archive SHA-256 | Assertions per compiler |
| --- | --- | ---: |
| [3.50.4](https://sqlite.org/2025/sqlite-amalgamation-3500400.zip) | `1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032` | 1,407 |
| [3.51.3](https://sqlite.org/2026/sqlite-amalgamation-3510300.zip) | `acb1e6f5d832484bf6d32b681e858c38add8b2acdfd42ac5df24b8afb46552b4` | 1,407 |
| [3.53.0](https://sqlite.org/2026/sqlite-amalgamation-3530000.zip) | `bf3733d7c71b3ab0f6fd8a9ea0052ad87fa037d94333e14ce09878ba3492c3b0` | 1,412 |
| [3.53.4](https://sqlite.org/2026/sqlite-amalgamation-3530400.zip) | `1e71ddf93849c6a6ecf58b827c0692073d2dd7ee40196158068f7b29f422e87d` | 1,417 |

The corpus 3.54.1 run checks 1,407 assertions. This includes 80
additional comparisons between reflected data targets and C referent types,
including flexible array elements and incomplete tags. All five runs check the
build metadata and reject references to the members absent in that release.
The [member comparison](../../../scripts/check-sqlite-abi-members.py)
uses Python 3 and Clang's complete record layouts. It compares the full
header record set and all direct member names in order, including those of
the 12 selected internal aggregates. The cursor-hints build must differ by
exactly one extra `pExpr` arm. GCC and Clang separately reject references
to the known missing members and check the P4 macro values.
The probe also requires a size mismatch when `SQLITE_ENABLE_EXPLAIN_COMMENTS` adds
`VdbeOp.zComment`.

`--pinned` uses Docker and the [corpus compiler pair](../../../corpus/sqlite/equivalence/native-compilers/manifest.json)
(GCC 14.2, Clang 19.1). Omit it to use host GCC and Clang. Both modes use
`-O2 -g0 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 -MMD -fPIC`
and stop at `-fsyntax-only`. Agreement with these C sources is compiler
evidence. The Lean proofs concern the declared types and C layout model.

## Limits

The header exposes 23 complete records, including FTS5, R-tree and snapshot
declarations. Their presence does not imply enabled extensions. The 9 private
structs and 3 unions are specific to these releases and configuration. The
flexible tails of `sqlite3_context` and `HiddenIndexInfo` contribute alignment
and zero elements to the base layout. Allocation lengths, active union arms,
bitfields, calling conventions and other build variants are outside this model.

The probe also checks two changes to the default flags, one at a time.
`SQLITE_DEBUG` grows [`Mem`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L24788)
from 56 to 72 bytes. `SQLITE_ENABLE_CURSOR_HINTS` adds the `Expr *pExpr` arm
to [`VdbeOp.p4`](../../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L17727)
while the union stays 8 bytes. Matching sizes alone cannot establish that the
member list matches the stock build. Neither option is enabled in the pinned
compiler pair or covered by the stock layout theorem.
