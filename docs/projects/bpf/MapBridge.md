# From BPF object sections to map effects

[Defs](../../../Silmaril/Machine/BPF/MapBridge/Defs.lean) and
[Thms](../../../Silmaril/Machine/BPF/MapBridge/Thms.lean) export
`Silmaril.Machine.BPF.MapBridge`. The bridge uses the public
[BTF](BTF.md), [Maps](Maps.md), [ISA](ISA.md), [Extended](Extended.md)
and [Loops](Loops.md) models. Its proofs relate these Lean models.

## Object inputs

`fromSections btf data symbols` decodes the little-endian `.BTF` bytes
and passes the graph and `.maps` bytes to `fromGraph`. The graph must
validate with eight-byte pointers and relocatable DATASECs. The adapter
requires one DATASEC named `.maps`. For a zero section size, supply ELF
symbol offsets by name. For a resolved size, offsets come from BTF and the
size must equal the supplied byte length. The adapter checks order, bounds,
non-overlap, global allocated VAR linkage, unique ASCII names and exact
struct sizes. The profile accepts zero section data only. The caller is
responsible for section identity, correct symbols and absence of initializer
relocations. Zero bytes alone cannot rule out pending relocations.

`members` interprets pointer-to-array bounds, typed pointers, single-entry
enums and flexible arrays of pointers to inner structs or function prototypes.
A typed pointer retains the original ID even when a typedef is needed to
resolve its byte size. Scalar ENUM uses signed 32-bit widening. As in libbpf,
the bound in a pointer-to-array field is independent of the element's type.
`parseStruct` delegates field policy and inner-map restrictions to
`Maps.Btf.parse`. The lower-level projections expect a checked graph.

* `sections_valid` and `section_roundtrip` connect byte sections and graphs.
* `declarations_sound` recovers a global VAR, its target size and the
  Maps declaration for every returned binding.
* `typed_pointee` and `typed_initial` connect resolved typed members to
  the same initial state or error as the five-word legacy record.

This profile excludes ELF parsing, CO-RE, extended legacy records, pinning,
nonzero initializers and map creation by the kernel. Creation assumes valid
plain metadata and the size and allocation conditions of Maps.

## VM effects and lifetime

`run fd cpu fuel program world` uses the Extended little-endian Linux
profile. `config` resolves one wide map-FD immediate to a symbolic handle.
`decodeCall` reads R1–R4 as required for lookup (1), update (2), delete
(3) and explicit per-CPU lookup (195). Key and value spans must be
initialized and must not wrap. Missing arguments, unsupported operations
and an unknown handle reject the call. Linux errors modeled by Maps return
the signed status in R0. A lookup miss returns NULL.

The profile supports HASH, ARRAY, PERCPU_HASH and PERCPU_ARRAY. One
`Maps.State` is threaded through `Extended.World.shared`. All map mutations
go through helpers. A successful lookup exposes the current bytes read-only
at model address `0x200000000`. `start` reserves this region. Its length is
the map value size. The handle `0x300000000` is a token. Input addresses
must respect the reserved space and the Extended stack.

The borrow ends at the next helper return. A new lookup may reuse the same
address. Callers must discard saved pointers at that boundary. Revocation
unmaps the region on a miss, update, deletion or errno return. Successful
lookups replace its contents. The VM uses raw integers and cannot distinguish
an old address from a fresh borrow at the same address. Direct write-through,
pointer identity, multiple live aliases, concurrent mutation, migration and
RCU lifetimes are outside this profile.

`step_helper` identifies the Extended step with a Maps helper followed by
VM resume. `decode_update`, `lookup_effect`, `update_effect` and
`delete_effect` connect register and memory inputs to the shared map.
`exposed_byte` checks reads and write protection. `exposed_frame` proves
that replacing this region leaves other addresses alone.

## Traversal

`forEachMap` supplies a stable snapshot to `Loops.bpfForEachMapElem`.
Arrays enumerate every index including zero defaults. Hashes use the table's
order, one choice among possible kernel orders. The CPU is fixed throughout.
`snapshot_exact` identifies the keys and values. `snapshot_lookup` proves
agreement with the VM lookup effect. `visits_bound` includes early stops.

Use `withCallbacks callbacks cpu` as the Extended driver to enable helper
164. R2 identifies a supplied total function, R3 carries its context and
R4 the flags. The function sees the map and key/value bytes and threads
program memory. `callback_effect` specifies the returned count or error,
memory and borrow revocation. The caller must supply callbacks that respect
memory ownership. The bridge does not execute callback bytecode or model
map changes during iteration.

## Sources

Linux v6.18 [BPF UAPI][bpf], [BTF UAPI][btf], [map macros][macros],
[libbpf declaration handling][libbpf], [helper dispatch][helpers],
[array traversal][array] and [hash traversal][hash] define the Linux
interfaces. Linux v5.15 supplies the [legacy record][old].
[RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html) specifies the
instruction encodings. The [Linux ABI][abi] gives the calling convention.
The synthetic addresses,
read-only borrow and snapshot are modeling assumptions.

[bpf]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h
[btf]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/btf.h
[macros]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/bpf_helpers.h
[libbpf]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/libbpf.c
[helpers]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/helpers.c
[array]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arraymap.c
[hash]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/hashtab.c
[old]: https://github.com/torvalds/linux/blob/8bb7eca972ad531c9b149c0a51ab43a417385813/tools/lib/bpf/bpf_helpers.h
[abi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/Documentation/bpf/standardization/abi.rst

## Offline reproduction

```sh
lake --wfail build +Silmaril.Machine.BPF.MapBridge.Tests
lake env leanchecker Silmaril.Machine.BPF.MapBridge Silmaril.Proofs.Machine.BPF.MapBridge
```

[Fixtures](../../../Silmaril/Machine/BPF/MapBridge/Fixtures.lean) contains
the original section bytes.
[Tests](../../../Silmaril/Machine/BPF/MapBridge/Tests.lean) executes encoded
programs from the modern and legacy initial states and exercises the inner
map API. The VM instruction sequences are written in Lean. Only the map
declarations come from compiled C.

To regenerate the sections in a scratch directory, save the pinned macro
header as `bpf_helpers.h`, the legacy header as `legacy.h` and the following
source as `map.c`. Clang 19.1.7 with the BPF target and GNU binutils suffice.
No kernel loading or BPF syscall is needed.

```c
#include "declarations.h"
#ifdef LEGACY
struct bpf_map_def counter __attribute__((section("maps"))) = {1,4,4,2,1};
#else
#define SEC __attribute__((section(".maps")))
typedef unsigned int u32;
struct Inner {
    __uint(type, 1);
    __uint(max_entries, 2);
    __uint(map_flags, 1);
    __type(key, u32);
    __type(value, u32);
} counter SEC;
struct Outer {
    __uint(type, 12);
    __uint(max_entries, 2);
    __type(key, u32);
    __array(values, struct Inner);
} outer SEC;
#endif
```

```sh
sed -n '/^struct bpf_map_def {/,/^};/p' legacy.h > declarations.h
grep -E '^#define __(uint|type|array)\(' bpf_helpers.h >> declarations.h
clang-19 -target bpfel -g -O2 -c map.c -o map.o
clang-19 -target bpfel -DLEGACY -O2 -c map.c -o old.o
objcopy -I elf64-little --dump-section .BTF=types.btf --dump-section .maps=data.bin map.o temp.o
objcopy -I elf64-little --dump-section maps=old.bin old.o temp.o
readelf -sW map.o
sha256sum types.btf data.bin old.bin
```

`counter` occupies bytes 0–39 and `outer` occupies bytes 40–63.
The original DATASEC has size zero and both offsets are zero. BTF IDs
and string offsets may change with the compiler.

| Section | Bytes | SHA-256 |
| --- | ---: | --- |
| `.BTF` | 558 | `fb647f2a9cf7ca81d750adc6cd1369316e379de78e7e3d7181a621d89091c18c` |
| `.maps` | 64 | `f5a5fd42d16a20302798ef6ed309979b43003d2320d9f0e8ea9831a92759fb4b` |
| `maps` | 20 | `6cb22076e9af06d6d006a05766b83959f6a78555f3556ddfe035d77b37e82126` |
