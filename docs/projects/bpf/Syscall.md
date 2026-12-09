# Map syscalls over shared objects

Import [Defs](../../../Silmaril/Machine/BPF/Syscall/Defs.lean) or
[Thms](../../../Silmaril/Machine/BPF/Syscall/Thms.lean) in
`Silmaril.Machine.BPF.Syscall`. This is a sequential Linux v6.18
process model over the public [Maps](Maps.md) API. It makes no OS calls.
Map command numbers, error codes and layouts are Linux-specific.
[RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html) specifies the ISA.

## Requests and responses

`invoke cfg store mem attr` accepts all 13 `Maps.Attr` commands.
`invokeBytes` decodes a command number and a complete, canonical
little-endian LP64 prefix with optional zero padding to 168 bytes.
Structural rejection returns `none`. Linux also accepts some shorter
inputs and ignores internal padding. The separate in/out attribute
buffer is assumed writable and disjoint from user data.

Both interfaces return the new store, memory, attribute and signed
result. `rc = none` marks an operation outside the semantic profile.
A nonnegative result is zero or a new FD. Negative results are kernel
statuses before libc translation. **Keep the entire response on error.**
A batch may have committed changes or written bytes even on an error.
The count is at offset 32. The next ID is at offset 4.

`Memory` maps byte addresses to optional initialized bytes. A present
byte is readable and writable. Use `install` to prepare regions.
Copies check the entire span, reject null or wrapping addresses, and
commit each span atomically. Earlier copies survive later faults. Linux
can also copy part of a faulting span. Assume non-overlapping key and
value buffers. Input and output cursors may share an address.

## Identity and permissions

Start with an empty `Store`. Objects are indexed by ID. FDs refer to
the object and carry access modes. The profile allocates increasing
IDs from 1 and descriptors from 3, without reuse. Closing the last FD
collects the object immediately. `Store.dup` and `Store.close` are
auxiliary process operations. There are no pins, program references,
inner-map references or concurrent holders.

* CREATE supports the six plain-value kinds in Maps. RDONLY (8) and
  WRONLY (16) apply to the new FD and are removed from permanent map
  flags. The two bits together are invalid.
* GET_NEXT_ID selects the least live ID greater than the start.
  A start at or above INT_MAX is invalid. GET_FD_BY_ID opens the live
  object with separate access flags. Both require the modeled
  CAP_SYS_ADMIN bit. Missing IDs return ENOENT.
* Element operations delegate to `Maps.State.syscall`. Reads and
  writes check the corresponding FD mode. FREEZE removes userspace
  write permission through all FDs, including newly opened ones.
  A second sequential freeze fails the write-permission check.
  A lookup-and-delete, including a queue or stack pop, can commit
  before a copy-out fault. Program writes are outside these calls.

## Batch behavior

| Kinds | Lookup | Lookup and delete | Update | Delete |
| --- | --- | --- | --- | --- |
| HASH, PERCPU_HASH | Whole buckets | Whole buckets | Sequential | Sequential |
| ARRAY, PERCPU_ARRAY | Next key | ENOTSUPP | Sequential | ENOTSUPP |
| QUEUE, STACK | ENOTSUPP | ENOTSUPP | ENOTSUPP | ENOTSUPP |

Plain values require zero `elem_flags`, including on update. In v6.18
the generic batch handlers reject NOEXIST and EXIST, and BPF_F_LOCK
requires a special BTF field. Generic handlers ignore `batch.flags`.
Both hash lookup handlers reject nonzero `batch.flags`. Permission,
unsupported-operation and flag errors precede count initialization.
A supported zero-count request does no copies.

* **Writes.** Update and delete process consecutive rows. The count
  reports the successful prefix before the first failure, including
  copy-in faults. Input and output cursors are unused.
* **Array lookup.** A null input starts at zero. Otherwise the cursor
  is the previous u32 key. An absent key restarts enumeration. The
  output cursor is the last copied key when count is positive.
  Filling the requested count returns success, even at the last index.
  Reaching the end earlier returns ENOENT with the rows already copied.
* **Hash lookup.** The cursor is a u32 bucket number even for short
  keys. A null input starts at bucket zero. `Platform.bucket` supplies
  a stable hash per object and key, reduced modulo capacity rounded
  up to a power of two. Within a bucket the model uses table order.
  Empty buckets are skipped. If the next bucket will not fit, its
  index is written for retry. The result is ENOSPC if nothing fit and
  success otherwise. Reaching the end returns ENOENT even with a
  full final page. An input at or beyond the end returns ENOENT
  with zero count and no cursor write.
* **Output faults.** Destructive hash lookup removes the bucket before
  copying keys and values. A row copy fault leaves count zero. The
  generic array path writes count before the cursor, whereas the hash
  path writes the cursor first. A failed cursor copy can therefore
  leave a positive count on arrays and zero on hashes.
* **Per-CPU rows.** Each row spans all possible CPUs in fixed order.
  Maps rounds each lane up to eight bytes and emits zero padding.
  Logical values exclude stride padding. Linux may retain other bytes
  in that padding.

Modeled statuses include EPERM (−1), ENOENT (−2), E2BIG (−7),
EBADF (−9), EFAULT (−14), EEXIST (−17), EINVAL (−22), ENOSPC (−28)
and internal ENOTSUPP (−524). Error precedence for multiple invalid
arguments is outside the contract.

## Proofs and scope

`abi_call` proves that canonical wire calls yield the entire structured
result re-encoded, including changed fields and errors.
`nextId_least`, `open_resolves`, `dup_resolves`, `resolve_save` and
`close_lifetime` describe identity and lifetime. `update_lookup` starts
from a successful independent single-lane `Maps.State.put` and proves
byte readback through a second FD. `freeze_alias` describes shared freeze.

`update_batch` and `mutate_prefix` relate dispatch to the fold of
successful row transitions and identify the first failing row.
`percpu_row` relates a packed row to a logical slot update.
`batch_bound` rules out count growth. `bucket_retry` specifies the
cursor and status at a bucket that will not fit. `bucket_removal`
specifies exactly which keys disappear.

Use reachable stores and feasible platform sizes. The model assumes
successful allocation, valid plain BTF metadata, a fixed CPU set and
a stable bucket assignment. It does not compute kernel hash seeds,
model copy faults in the attribute buffer, or cover locking, races,
resource limits, special fields, map-in-map or deferred destruction.
The proofs compare Lean transitions and do not verify kernel C.

## Pinned Linux v6.18 sources

* [UAPI layouts and commands](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h)
* [Object management, permissions, generic batches and dispatch](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/syscall.c)
* [Hash bucket traversal](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/hashtab.c#L1680-L1908)
* [Array operations](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arraymap.c)
* [Queue and stack operations](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/queue_stack_maps.c)
* [Generic errno values](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/asm-generic/errno-base.h)
* [Internal errno values](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/errno.h)

## Offline checks

```sh
lake --wfail build +Silmaril.Machine.BPF.Syscall.Tests
lake env leanchecker Silmaril.Machine.BPF.Syscall Silmaril.Proofs.Machine.BPF.Syscall
```

[Tests](../../../Silmaril/Machine/BPF/Syscall/Tests.lean) uses three
command prefixes emitted by the following C program. Save the pinned
UAPI as `bpf.h` alongside `sys.c` on x86-64 Linux with the system
Linux types and `bpf_common.h`. Compile with
`cc -std=gnu11 -Wall -Werror sys.c -o sys`. The SHA-256 of the three
newline-terminated hex lines from `./sys` is
`fabdbcefd56e83bd30402d61cd6ec8d5ee1b397532214fdd8c0cafc85905226b`.

```c
#include "bpf.h"
#include <stddef.h>
#include <stdio.h>
#include <string.h>

static void dump(const union bpf_attr *p, size_t n) {
    for (size_t i=0; i<n; i++) printf("%02x", ((const unsigned char *)p)[i]);
    putchar('\n');
}
int main(void) {
    union bpf_attr a;
    memset(&a,0,sizeof a);
    a.batch.keys=16; a.batch.values=32; a.batch.count=3; a.batch.map_fd=3;
    dump(&a,sizeof a.batch);
    memset(&a,0,sizeof a);
    a.start_id=0; a.next_id=99;
    dump(&a,offsetof(union bpf_attr,next_id)+4);
    memset(&a,0,sizeof a);
    a.map_id=1; a.open_flags=BPF_F_RDONLY;
    dump(&a,offsetof(union bpf_attr,open_flags)+4);
}
```
