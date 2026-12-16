# C declaration names

Import [CName.Defs](../../Silmaril/Prelude/CName/Defs.lean) to attach the
source spelling of a struct or union to a carrier or a family descriptor.
The module requires no reflection, ABI, layout or codec.

`HasCName x` records one `CName.Decl`. Its constructor identifies the C
aggregate kind. Its `tag` is `.named "identifier"`, `.anonymous` if the
source omits a tag, or `.unknown` if tag information is unavailable.
`typedef?` records one chosen typedef or `none` if none is recorded.
The strings omit the C keywords `struct`, `union` and `typedef`.
A typedef can name an anonymous aggregate. Multiple typedefs can refer
to the same tag.

## Carriers and descriptor values

```lean
module
import Silmaril.Prelude.CName.Defs

open Silmaril

inductive Source where
  | stream | signalMask

instance (f : Source) : HasCName f where
  decl := match f with
    | .stream => .struct (.named "_IO_FILE") (some "FILE")
    | .signalMask => .struct .anonymous (some "sigset_t")

inductive CStream
instance : HasCName CStream := ⟨cNameOf Source.stream⟩
instance : CName.Agrees CStream Source.stream := ⟨rfl⟩

example : cNameOf CStream = cNameOf Source.stream := CName.Agrees.eq
example : (cNameOf Source.signalMask).tag = .anonymous := rfl
#check_failure cNameOf (Source.stream, Source.signalMask)
```

The key is the value `f`. This works even if different values have the
same tag type and field types. `CName.Agrees T f` is an explicit proof of
equality of the whole declaration name. It says nothing about the fields,
layout, completeness or active arm. There is no automatic transfer along
isomorphisms. A reducible Lean alias shares the original instance. Use a
distinct descriptor if a second source spelling matters.

The [glibc examples](../../Silmaril/Prelude/CName/Examples.lean) use local
instances for the GNU feature set. See glibc 2.41's
[FILE](https://github.com/bminor/glibc/blob/glibc-2.41/libio/bits/types/FILE.h),
[signal value](https://github.com/bminor/glibc/blob/glibc-2.41/signal/bits/types/__sigval_t.h)
and [signal mask](https://github.com/bminor/glibc/blob/glibc-2.41/sysdeps/unix/sysv/linux/bits/types/__sigset_t.h).
The tag of `union sigval` depends on feature macros.

## SQLite

```lean
module
import Silmaril.Formats.Sqlite.ExtensionABI.CName.Defs

open Silmaril Silmaril.SqliteABI

example : cNameOf (Stable.Struct .indexConstraint) =
    .struct (.named "sqlite3_index_constraint") none := rfl
example : cNameOf (V35401.Union .funcLinks) = .union .anonymous none := rfl
example : cNameOf V35304.P4 = cNameOf V35401.P4 := rfl
example (h : Handle) : CName.Agrees (Stable.Opaque h) h := inferInstance
example : partialLayoutOf (Stable.Opaque .apiRoutines) = .error .opaque := rfl
```

The optional [core adapter](../../Silmaril/Formats/Sqlite/ABI/CName/Defs.lean)
names the declaration code and its nominal `Object`. It covers the
[stock catalogue](formats/sqlite-abi.md) in the five pinned builds. Three
[nested tags](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h#L7888-L7905)
have no same-spelling typedef. The layout label for
[`FuncDef.u`](../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L19182-L19185)
is a C expression. Its union has no tag. The private structs use the
catalogue typedef, such as `sqlite3_value` for the type also called `Mem`.

The [extension adapter](../../Silmaril/Formats/Sqlite/ExtensionABI/CName/Defs.lean)
also names the complete tables. Their name agrees with the opaque
declaration in `sqlite3.h`. Different releases can have the same name
and different fields. Neither adapter assigns an aggregate name to a
pointer, scalar typedef, callback or array.

## Shared attribute options

[Derive](../../Silmaril/Prelude/CName/Derive.lean) exports the
`cNameOption` syntax category and a meta-level parser for attribute authors.
Use `c_tag = "name"` or `c_anonymous`. Either can be combined with
`c_typedef = "name"`. The typedef option alone leaves the tag unknown.
No options yield `none` so the caller can leave the instance open.

Pass the raw option nodes and the outer declaration kind to
`CName.Derive.parse options isUnion`. A bare union uses `true`.
A struct containing a discriminant and a union payload uses `false`.
The parser rejects empty strings, duplicates and conflicting tag options.
It does not validate C syntax or derive spelling from Lean names.
`Lean.toExpr` converts the result to a term. The parser itself emits no
instances and adds no names to payloads.

## Verify

```sh
make check CHECK_TARGETS=+Silmaril.Formats.Sqlite.ExtensionABI.CName.Axioms
lake env leanchecker --fresh Silmaril.Formats.Sqlite.ExtensionABI.CName.Axioms
```
