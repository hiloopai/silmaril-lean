# Libc object layouts on x86-64 Linux

[LibC.Defs](../../../Silmaril/Prelude/LibC/Defs.lean) describes selected glibc
declarations with nominal Lean type tags. The tags have no constructors.
Query size, required alignment and field offsets in bytes without a codec,
a live C object or a choice of active union arm.

```lean
module
import Silmaril.Prelude.LibC.Thms
import Silmaril.Prelude.LayoutTree.Traversal.Defs
open Silmaril Silmaril.LibC

example : (layoutOf Iovec).toPair = (16, 8) := by decide +kernel
example : Pollfd.record.defaultLayout.offset 2 = 6 := by decide +kernel
example : (LayoutLike.layout (treeOf Itimerspec)).size = 32 := by decide +kernel
example : ((treeOf Itimerspec).leafAt? [1, 1]).map (·.offset) = some 24 := by decide +kernel

example {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar] :
    (treeIn abi Sigval).layout = layoutIn abi Sigval :=
  HasLayoutTreeIn.layout_eq (abi := abi) (T := Sigval)

example : partialLayoutOf FILE = .error .opaque := rfl
example : LookupLayoutTree.tree? FILE = none := rfl
example : (layoutOf FilePtr).toPair = (8, 8) := rfl
```

## What the tags describe

The default is Linux x86-64 System V, LP64. The probe selects
`_POSIX_C_SOURCE=200809L` with [Debian glibc 2.41-12+deb13u4](https://snapshot.debian.org/package/glibc/2.41-12%2Bdeb13u4/).
The scalar ranks are properties of that build. POSIX does not fix these sizes.

| C rank | Lean tags for the typedefs |
| --- | --- |
| `long` | `SSizeT`, `PtrdiffT`, `IntptrT`, `OffT`, `TimeT`, `ClockT`, `SusecondsT` |
| `unsigned long` | `SizeT`, `UintptrT`, `NfdsT` |
| `int` | `PidT` |
| `unsigned int` | `UidT`, `GidT`, `ModeT`, `SocklenT` |

| Tag | Members in index order | Size / alignment | Offsets |
| --- | --- | --- | --- |
| `Timespec` | tv_sec, tv_nsec | 16 / 8 | 0, 8 |
| `Timeval` | tv_sec, tv_usec | 16 / 8 | 0, 8 |
| `Itimerspec`, `Itimerval` | it_interval, it_value | 32 / 8 | 0, 16 |
| `Iovec` | iov_base, iov_len | 16 / 8 | 0, 8 |
| `Pollfd` | fd, events, revents | 8 / 4 | 0, 4, 6 |
| `Sigval` | sival_int, sival_ptr | 8 / 8 | 0, 0 |

Use `treeOf T` for the [labeled record](../layout-trees.md) or `T.record` for indexed
[C layout](c-layout.md) operations. `CLayout.HasType.ty T` embeds the
declaration in another record or array. The
[examples](../../../Silmaril/Prelude/LibC/Examples.lean) place two
`iovec` elements and a `sigval` after a one-byte tag. Packing that outer
struct moves the second `iov_len` to byte 25. The inner stride stays 16.
The same examples use [`@[c_struct layout=Target.i386SysV]`](../byte-struct-derive.md)
on a notification with an `Itimerspec` and a `Sigval`. This selects an
i386 default for the notification alone. Its `timer.it_value.tv_nsec`
starts at byte 16 by default and byte 32 with an explicit x86-64 query.
The nested names survive derivation without a byte codec.

`layoutIn abi T`, `treeIn abi T` and `T.record.layout abi` vary the
[scalar profile](scalar-abis.md) while keeping the ranks and member lists
above fixed. For example, on the i386 scalar table the modeled `Timespec`
occupies eight bytes. A different libc, x32, or a 32-bit build using
`_TIME_BITS=64` or `_FILE_OFFSET_BITS=64` can require different
declarations. Profile substitution alone does not model those headers.

The [theorems](../../../Silmaril/Prelude/LibC/Thms.lean) cover pointer
storage, equal geometry of the two time records and overlap of both
`sigval` arms. Geometry gives no permission to dereference a pointer,
reinterpret a value or read padding.

## Opaque streams

`FILE` has only partial providers. `partialLayoutIn abi FILE` returns
`.error .opaque` and `LookupLayoutTreeIn.tree? abi FILE` returns `none`.
This is a modeling decision. Glibc's
[struct_FILE.h](https://sourceware.org/git/?p=glibc.git;a=blob;f=libio/bits/types/struct_FILE.h;hb=glibc-2.41)
exposes implementation details through `stdio.h`, so `sizeof(FILE)` can
compile there. `FilePtr` models `FILE *` as a pointer leaf and never asks
for the pointee's layout.

## Reproduce the checks

From the repository root, run the Lake assertions and transitive axiom audit
with the [pinned Lean toolchain](../../../lean-toolchain).

```sh
lake build --wfail +Silmaril.Prelude.LibC.Axioms
```

The [opt-in script](../../../scripts/libc-layout/check.sh) also replays the
four libc modules over their compiled imports and runs both compiler probes.
It needs Docker on Linux amd64 and network access for the first image build.

```sh
scripts/libc-layout/check.sh
```

The [image](../../../scripts/libc-layout/Dockerfile) pins the Debian base by
digest, the signed archive by snapshot date, GCC 14.2.0-19, Clang
1:19.1.7-3+b1 and the glibc headers. The
[emitter](../../../scripts/libc-layout/Emit.lean) queries the Lean instances
and writes expected measurements separately from the C source. Both compilers
use the real system headers. Each native executable prints `sizeof`,
`_Alignof` and `offsetof` results for comparison by expression and value.
Thirty compile-time type checks cover the typedefs and all immediate record
members, including signedness and the nested timer types.

The generated matrix takes all ordered pairs of seven member types and
varies struct versus union and natural versus
[GNU packed](https://gcc.gnu.org/onlinedocs/gcc/Common-Type-Attributes.html)
placement. Each of the 196 cases is also embedded as a two-element array
in two outer structs with independent packing. A nine-byte array paired
with a double tests a union whose widest and most aligned arms differ.
The script checks the measurement count and compares all 5,174 results per
compiler. These finite checks cover this build and these declarations.

For typed fields, socket messages, Linux UAPI records and pointer metadata,
see the [libc reflection guide](libc-reflection.md).
