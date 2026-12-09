# Linux BPF maps

Import [Defs](../../../Silmaril/Machine/BPF/Maps/Defs.lean) for pure operations
or [Thms](../../../Silmaril/Machine/BPF/Maps/Thms.lean) for the proofs.
The namespace is `Silmaril.Machine.BPF.Maps`. The only external Lean import is
`Init`. [RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html) specifies the
instruction set. The map numbers, command layouts, helper IDs and operation
rules here are Linux-specific.

## Declaration and BTF boundary

* `Legacy.decode` reads exactly five little-endian unsigned 32-bit words
  from a historical libbpf `maps` record. `Legacy.spec` interprets the
  type, key size, value size, entry limit and flags. Extended records,
  vendor variants and section discovery are excluded. Current libbpf
  rejects the legacy section.
* `Btf.parse resolve members` interprets a named struct in `.maps` strictly.
  Supply a list of `Btf.Member` in BTF order and a `Btf.Structs` callback
  from inner struct ID to members. A BTF adapter must first check references,
  kinds, offsets and object sizes, resolve names, and skip modifiers and
  typedefs where libbpf does. Keep the original pointee ID for typed fields.
  The interface needs no imports from the BTF implementation.

| C declaration | Resolved member shape | Meaning |
| --- | --- | --- |
| `__uint(field, n)` | PTR → ARRAY[n] of int | Array bound, independent of pointer contents |
| `__type(key, T)`, `__type(value, T)` | PTR → object(ID, size) | Size includes internal and trailing C padding |
| `__ulong(map_extra, n)` | ENUM or ENUM64 with one entry | Adapter supplies the widened u64, including sign extension for ENUM |
| `__array(values, T)` | ARRAY[0] → PTR → struct or function prototype | Last member of a map of maps or program array |

Integer fields include `type`, `max_entries`, `key_size`, `value_size`,
`map_flags`, `numa_node`, `pinning` (0 or 1) and `map_extra`.
Conflicting nonzero sizes, unknown or repeated names, unknown or unspecified
kinds, inner pinning and recursive `values` are rejected. Missing ordinary
fields default to zero. Parsing and creation are separate checks.

`Btf.Decl.create` takes the BTF and template FDs and applies the first
create attempt's kind-specific BTF suppression. Names, pinning, initializer
relocations, loader adjustments and retries are external.
`typed_parse` preserves pointee IDs. `common_initial` equates both paths'
initial logical states or errors for the conventional typed declaration with
matching sizes and nonzero IDs. It assumes plain values if used to describe
Linux. It does not equate loader metadata. `sized_create` equates the entire
create payload for the five size-only members with no additional FDs.
`legacy_roundtrip` connects the five words to their serialized form.

## UAPI and supported observations

`MapType` enumerates distinct codes 0–33, including UNSPEC and the two
deprecated storage codes with aliases. 34 is the sentinel. The executable
profiles below cover eight kinds. Others, including LRU, LPM trie, program
arrays, ring buffers, storage maps, struct ops and arena, have no state
transitions here.

| Kinds | Logical state and update rules |
| --- | --- |
| HASH, PERCPU_HASH | Partial function on full key bytes. ANY inserts or replaces, NOEXIST requires absence, EXIST requires presence. A new key at capacity fails with E2BIG. Deletion removes every CPU's value for the key. |
| ARRAY, PERCPU_ARRAY | Total on u32 indices below capacity, initially zero. Sparse overrides implement preallocated slots. NOEXIST fails with EEXIST, out-of-range update with E2BIG, ordinary deletion with EINVAL. |
| QUEUE, STACK | Keyless bounded sequence, FIFO or LIFO. ANY fails at capacity. EXIST discards the oldest entry when full, even on a stack. NOEXIST is invalid. |
| ARRAY_OF_MAPS, HASH_OF_MAPS | Sparse references with a single inner template. Array updates require ANY. Hash updates obey the ordinary hash rules. Empty slots have no reference. |

Start with `Spec.initial` or `Create.initial` for plain data. Creation checks
nonzero capacity and value size, kind-specific key size, and positive CPU
count. Supported creation flags are zero and, on hashes, NO_PREALLOC.
Assume feasible kernel sizes, successful allocation, a valid name and
already checked BTF metadata without special fields. `Error.outside`
indicates a profile boundary and has no errno. `Error.status` gives negative
Linux status values for modeled failures. Multiple invalid arguments need
not reproduce kernel error precedence.

* `State.view` observes the sparse table as a function from bytes to optional
  CPU slots. `put_refines`, `hash_refines`, `array_refines` and
  `delete_refines` specify changes at the selected and all other keys.
  Separate theorems cover key uniqueness, hash capacity and sequence capacity.
* `State.syscall` takes one read/write FD, a byte reader and an `Attr`.
  `State.syscallBytes` first decodes the request. On success the reply
  describes the new state and optional output write. Copy-out is assumed
  successful. Keyless operations use a null key. Next-key restarts on an
  absent key. Hash enumeration uses one model order. Freeze prevents further
  syscall writes. `syscall_encode` proves consistency of both entry points.
* `State.helper` takes a current CPU and resolved arguments. Helpers 1 and
  195 return symbolic references or NULL. `ValueRef.read` observes the
  immediate result. Helpers 2, 3 and 87–89 update, delete, push, pop or peek.
  Freeze leaves program writes enabled. Error results omit output-buffer
  effects, including zeroing on an empty queue or stack helper read.
* Per-CPU syscalls use all possible CPUs with stride rounded up to eight
  bytes. The profile numbers CPUs densely from zero. `pack` canonicalizes
  padding to zero. Linux may preserve other padding bytes. Only logical
  slot contents are compared. `slots_roundtrip`, `percpu_update` and
  `lane_refines` connect this buffer to helper updates and zero initialization
  on other CPUs. Padding *inside* a key or value remains observable.
* `Btf.MapDecl.initialOuter` takes a parsed template. `Create.initialOuter`
  resolves a template FD. Neither installs an entry. `Outer.update` takes
  an FD, `Outer.lookupId` returns ID bytes and `Outer.lookup` gives the
  helper-visible map reference. `outer_refines` relates all three.
  Compatibility assumes plain inner maps from the six supported kinds,
  matching kind, sizes and flags, and equal capacity for ordinary ARRAY.
  FD lifetimes, reference counting and dynamic inner array sizing are excluded.

These are sequential contracts on reachable states with valid program
arguments. Concurrent calls, pointer writes, RCU lifetimes, migration,
lock contention, spin locks and BPF_F_LOCK semantics are excluded.
There is no atomic snapshot guarantee across CPUs or linearizability claim.
The refinement proofs compare Lean representations. They do not verify
kernel C, libbpf, a verifier, or execution on a host.

## Little-endian LP64 layout

`Attr.cmd` is separate from the payload. `Attr.encode` ends immediately
after the command's last field. `Attr.unionBytes` adds empty space up to
168 bytes (union alignment 8). The decoder zero-extends short inputs,
ignores internal padding and rejects nonzero command tails or inputs over
168 bytes. Linux can also accept larger zero-tailed arguments.
`attr_padded_roundtrip` covers every zero extension within this bound.

| Command numbers | Extent in bytes | Field offsets |
| --- | ---: | --- |
| 0 create | 92 | Five words at 0–16, inner FD 20, NUMA node 24, 16 name bytes 28, ifindex 44, BTF FD and IDs 48–60, extra 64, signed FDs 72 and 76, exclusive hash address 80 and size 88. C member struct rounds up to 96. |
| 1 lookup, 2 update, 21 lookup and delete | 32 | FD 0, padding 4–7, key address 8, value address 16, flags 24 |
| 3 delete, 4 next key, 22 freeze | 16, 24, 4 | Same prefix, next key aliases value |
| 12 next ID, 14 FD by ID | 8, 12 | Start or map ID 0, next ID 4, open flags 8 |
| 24–27 batch | 56 | Four addresses 0–24, count 32, FD 36, element flags 40, flags 48 |

Batch and ID commands have codecs only. The API omits general object
commands, FD allocation, token handling, mmap and special BTF records.

## Pinned sources

* Linux v6.18 [UAPI][uapi], [macros][macros], [libbpf parser and creation][loader].
* Linux v6.18 [syscall dispatch][sys], [helper dispatch][helpers],
  [hash][hash], [array][array], [queue and stack][seq], [map references][refs].
* Linux v5.15 [historical declaration][legacy].

[uapi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h
[macros]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/bpf_helpers.h
[loader]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/libbpf.c
[sys]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/syscall.c
[helpers]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/helpers.c
[hash]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/hashtab.c
[array]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arraymap.c
[seq]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/queue_stack_maps.c
[refs]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/map_in_map.c
[legacy]: https://github.com/torvalds/linux/blob/8bb7eca972ad531c9b149c0a51ab43a417385813/tools/lib/bpf/bpf_helpers.h

## Reproduce the checks

```sh
lake --wfail build +Silmaril.Machine.BPF.Maps.Tests
lake env leanchecker Silmaril.Machine.BPF.Maps Silmaril.Proofs.Machine.BPF.Maps
```

[Tests](../../../Silmaril/Machine/BPF/Maps/Tests.lean) includes five C byte
dumps and resolved BTF fixtures. To reproduce them in a scratch directory
on x86-64 Linux, save the pinned UAPI as `bpf.h`, the v6.18 macros as
`bpf_helpers.h`, the v5.15 header as `legacy.h` and the following program
as `oracle.c`. System Linux types and `bpf_common.h` are required.
The create sample deliberately fills mutually incompatible fields to test
layout. This program makes no BPF calls.

```sh
sed -n '/^struct bpf_map_def {/,/^};/p' legacy.h > declarations.h
grep -E '^#define __(uint|type|array)\(' bpf_helpers.h >> declarations.h
cc -std=gnu11 -O0 -gbtf -Wall -Werror oracle.c -o oracle
./oracle | sha256sum
objcopy --dump-section .BTF=types.btf oracle
```

The five newline-terminated hex lines have SHA-256
`5bd4fc646c5175ae29a2d01f1cde35945d9b8141fb01fd21ff0b907a1572199f`.
GCC 14.2.0 assigned Key, Inner and Outer IDs 75, 76 and 83.
IDs vary by compiler and headers. Compare member shapes and offsets
after renumbering.

```c
#include "bpf.h"
#include "declarations.h"
#include <stddef.h>
#include <stdio.h>
#include <string.h>
struct Key { __u8 tag; __u32 port; };
struct Inner {
    __uint(type, BPF_MAP_TYPE_HASH);
    __uint(max_entries, 257);
    __uint(map_flags, BPF_F_NO_PREALLOC);
    __type(key, struct Key);
    __type(value, __u64);
} inner __attribute__((section(".maps")));
struct Outer {
    __uint(type, BPF_MAP_TYPE_ARRAY_OF_MAPS);
    __uint(max_entries, 2);
    __type(key, __u32);
    __array(values, struct Inner);
} outer __attribute__((section(".maps")));
_Static_assert(sizeof(inner)==40 && offsetof(struct Inner,key)==24, "inner");
_Static_assert(sizeof(outer)==24 && offsetof(struct Outer,values)==24, "outer");
_Static_assert(sizeof(struct Key)==8 && offsetof(struct Key,port)==4, "key");
_Static_assert(sizeof(struct bpf_map_def)==20 && _Alignof(struct bpf_map_def)==4, "legacy");
_Static_assert(sizeof(union bpf_attr)==168 && _Alignof(union bpf_attr)==8, "union");
static void dump(const void *p, size_t n) {
    for (size_t i=0; i<n; i++) printf("%02x", ((const unsigned char *)p)[i]);
    putchar('\n');
}
int main(void) {
    struct Key k;
    memset(&k,0,sizeof k);
    k.tag=0xaa; k.port=0x12345678;
    dump(&k,sizeof k);
    struct bpf_map_def d={BPF_MAP_TYPE_HASH,sizeof k,8,257,BPF_F_NO_PREALLOC};
    dump(&d,sizeof d);
    union bpf_attr a;
    memset(&a,0,sizeof a);
    a.map_type=1; a.key_size=8; a.value_size=8; a.max_entries=257; a.map_flags=1;
    a.inner_map_fd=6; a.numa_node=7; memcpy(a.map_name,"test",5);
    a.map_ifindex=8; a.btf_fd=9; a.btf_key_type_id=10; a.btf_value_type_id=11;
    a.btf_vmlinux_value_type_id=12; a.map_extra=0x123456789abcdef0ULL;
    a.value_type_btf_obj_fd=-1; a.map_token_fd=-2;
    a.excl_prog_hash=0xfedcba9876543210ULL; a.excl_prog_hash_size=32;
    dump(&a,offsetof(union bpf_attr,excl_prog_hash_size)+4);
    memset(&a,0,sizeof a);
    a.map_fd=3; a.key=0x1122334455667788ULL; a.value=0x8877665544332211ULL;
    a.flags=BPF_EXIST;
    dump(&a,offsetof(union bpf_attr,flags)+8);
    memset(&a,0,sizeof a);
    a.batch.in_batch=1; a.batch.out_batch=2; a.batch.keys=3; a.batch.values=4;
    a.batch.count=257; a.batch.map_fd=5; a.batch.elem_flags=6; a.batch.flags=7;
    dump(&a,sizeof a.batch);
}
```
