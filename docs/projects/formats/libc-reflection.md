# Typed glibc and Linux UAPI records

[LibC.Reflection.Thms](../../../Silmaril/Prelude/LibC/Reflection/Thms.lean)
adds [ordered field types](../c-reflection.md), physical projections and pointer classifications
to the [existing libc tags](libc-layout.md). Their identities, codecs and
layout instances are unchanged. The
[Linux declarations](../../../Silmaril/Prelude/LibC/Linux/Defs.lean)
also expose typed Lean field projections through `@[c_struct]`.

```lean
module
import Silmaril.Prelude.LibC.Reflection.Thms
open Silmaril Silmaril.LibC Silmaril.CReflect

example : (StructLike.fields Msghdr).type Msghdr.field.msg_iov = TypedPtr Iovec := rfl
example : ((bindingOf Msghdr).field (0 : Fin 1) Msghdr.field.msg_iov).offset = 16 :=
  by decide +kernel
example : (PointerMeta.fields Msghdr (0 : Fin 1)).direct.map Fin.val = [0, 2, 4] :=
  by decide +kernel
example : PointerMeta.indirect Mmsghdr (0 : Fin 1) = [Mmsghdr.field.msg_hdr] := rfl
example : PointerFree Linux.FutexWaitv := by decide +kernel
```

Each struct has one variant. Its fields have declaration-order indices.
`Sigval` has two alternatives, each with one field at offset zero. The
int arm is pointer-free and the other arm holds a pointer directly.
`PointerMeta.ArmInfo Sigval` supplies independent evidence for each
arm from its sole field. Both `Full` and `FullIn` reject classifying
the pointer arm as free. Conversely, if a field table incorrectly
reports no pointers, the arm evidence still identifies the pointer
inside a containing record or nonempty array. An empty list of pointer
paths alone cannot establish pointer freedom.
`(bindingOf Sigval).flatten` retains the whole union's storage even when
a smaller arm is selected. It does not identify a live object's active arm.

## Reading pointer metadata

`Msghdr.msg_iov` points to `Iovec`. Both `msg_name` and `msg_control`
are `void *` in glibc. `Mmsghdr` embeds `Msghdr` by value, so `msg_hdr`
contains pointers indirectly. Classification never follows a pointer.
`PointerMeta.Full` checks agreement with the selected tree and each
field provider. `PointerMeta.FullIn` checks an explicit ABI. Missing
child evidence stays unknown and cannot establish `PointerFree`.
`FilePtr` declares `FILE` as its target with unspecified nullability.
`FILE` itself stays opaque and its pointer metadata is unknown.

The [Lake examples](../../../Silmaril/Prelude/LibC/Reflection/Examples.lean)
check `FullIn` for all 15 declarations under any aligned C scalar ABI.
This certifies the classification of the declared slots. It does not
certify that a Lean address carrier fits them or that another platform
declares the same fields. The original libc typedef tags have no values,
so `Msghdr` and `Mmsghdr` can be inspected but cannot be constructed.

`TypedPtr T` uses a 64-bit address carrier that can represent zero.
This says nothing about whether a particular operation accepts null, array
bounds, ownership, validity or dereferencing. `PointerIn abi P` checks
that the carrier's width and geometry fit the selected pointer slot.
For i386, `TypedPtr Iovec UInt32` fits and `TypedPtr Iovec` does not.

`SocketFD` is a C int descriptor. Linux `futex_waitv.uaddr` holds a
user address in an integer slot of type `__u64`. Its address role does
not change the slot's C type. Pointer freedom here refers to the absence
of stored C pointers. No syscall executes and no memory is accessed.

## Scope and storage

The default is Linux x86-64 System V LP64. Sizes and alignments are bytes.

| C declaration | Lean type in `Silmaril.LibC` | Size / alignment |
| --- | --- | --- |
| `struct in_addr` | `InAddr` | 4 / 4 |
| `struct sockaddr` | `Sockaddr` | 16 / 2 |
| `struct sockaddr_in` | `SockaddrIn` | 16 / 4 |
| `struct msghdr` | `Msghdr` | 56 / 8 |
| `struct mmsghdr` | `Mmsghdr` | 64 / 8 |
| `struct __kernel_timespec` | `Linux.KernelTimespec` | 16 / 8 |
| `struct __kernel_itimerspec` | `Linux.KernelItimerspec` | 32 / 8 |
| `struct futex_waitv` | `Linux.FutexWaitv` | 24 / 8 |

`KernelTimespec` uses two signed long long slots. Glibc `Timespec`
uses `time_t` and long. Their LP64 layouts coincide. Under the i386
scalar profile the kernel declaration still occupies 16 bytes while
the modeled glibc declaration occupies 8. A different libc or time64
build needs its own declaration check.

`Sockaddr.sa_data` is an inline array of plain char. `SockaddrIn.sin_zero`
is an 8-element unsigned char array in this build. `sin_addr` embeds
`InAddr`. These descriptions concern native in-memory placement. Packing
an enclosing record can change effective alignment. A network packet
requires its own byte order and framing. In particular, reflecting
`sin_port` and `s_addr` performs no host/network conversion.

## Reproduce

Use the pinned Lean toolchain and Docker on Linux amd64.

```sh
lake build --wfail +Silmaril.Prelude.LibC.Axioms
scripts/libc-layout/check-reflection.sh
scripts/libc-layout/check.sh
```

The [reflection check](../../../scripts/libc-layout/check-reflection.sh)
runs the transitive axiom audit and a fresh kernel replay, including imports.
The [Lean emitter](../../../scripts/libc-layout/Reflect.lean) takes names
and types from reflected slots and offsets from the selected bindings.
For each field it instantiates a C spelling at the reflected type.
The [pinned image](../../../scripts/libc-layout/Dockerfile) checks
`_GNU_SOURCE` with
[glibc 2.41](https://snapshot.debian.org/package/glibc/2.41-12%2Bdeb13u4/)
and [Linux UAPI 6.12.107](https://snapshot.debian.org/package/linux/6.12.107-1/).
The two compilers check 15 records, 39 fields, five nested offsets and
the return type of `socket`. Both must reject changing either `msg_iov`
or `uaddr` to `void *`, even though the width stays eight bytes.
The separate POSIX probe still runs the original generated matrix.
