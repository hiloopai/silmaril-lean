# Specialized Linux BPF maps

Import [Defs](../../../Silmaril/Machine/BPF/SpecialMaps/Defs.lean) for
operations or [Thms](../../../Silmaril/Machine/BPF/SpecialMaps/Thms.lean)
for theorems. The namespace is `Silmaril.Machine.BPF.SpecialMaps`.
[Maps](Maps.md) supplies the kind codes, declaration and command codecs,
byte tables, per-CPU lanes and ordinary hash semantics. The only external
Lean dependency is `Init`.

[RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html) specifies the ISA.
The map and helper contracts here come from the Linux v6.18 [UAPI][uapi],
[syscall dispatch][sys] and implementations linked below. The theorems
characterize the Lean operations. Equivalence to the C implementations is
unproved.

## Entry points and assumptions

1. Pass a `Maps.Create` from the declaration or command decoder to
   `initial c possibleCpus seed`. `checkCreate` checks the restricted
   shapes below. The CPU count is positive, with contiguous possible CPU
   IDs from zero. The seed is a supplied u32.
2. Use `State.syscall env fd read attr` or
   `State.syscallBytes env fd read cmd bytes` for one open map FD.
   `Objects.resolve kind fd` supplies an eligible object's stable identity
   or a map-specific error. Programs have u32 IDs, sockets have u64
   cookies, and distinct live owners have distinct IDs. `Objects.device`
   checks an interface index in the selected network namespace.
   `Maps.Read` supplies input bytes. `Reply.write` describes one successful
   copy out, if any.
3. For helper or lifecycle operations, match `State.body`, apply the
   family operation, and replace that body with the result. Keep the spec,
   CPU count and freeze bit fixed. `State.program slot` exposes the
   program ID directly. The operations model observations of helper
   arguments and results. There is no VM or memory-access dispatcher here.

Use states reached from `initial`, correctly sized arguments to internal
operations, plain values, LE LP64, and 4096-byte pages. Assume valid
names, BTF types/layouts and object compatibility, sufficient permissions,
feasible allocation sizes, platform limits including NR_CPUS and the
stack-depth sysctl, and successful allocation unless explicitly modeled.
Local storage requires nonzero BTF key/value IDs. Struct ops requires a
nonzero vmlinux value ID. The caller validates their descriptors and
type references. No token, inner map FD, device offload or special BTF
fields. Creation flags default to zero except where listed. Additional
flags, including NO_COMMON_LRU, are outside this profile.

The interface covers create (0) separately, lookup/update/delete/next key
(1–4), lookup-and-delete (21) for LRU and stack traces, and freeze (22)
for plain maps other than struct ops. A frozen FD rejects writes.
Lookup flags must be zero. Update modes ANY/NOEXIST/EXIST are 0/1/2.
LOCK, batch commands, object enumeration, pinning, mmap and FD lifetimes
are excluded. For unordered hashes, enumeration chooses the table order.
`Error.status` gives a negative Linux status or `none` for
`.common .outside`. Internal ENOTSUPP (524) and EOPNOTSUPP (95) are
distinct. Simultaneous error precedence and effects of failed output
copies are outside the contract.

## Coverage by UAPI code

`family_none` identifies exactly the excluded kinds. Code 0 is UNSPEC.
[Maps](Maps.md) handles 1, 2, 5, 6, 12, 13, 22 and 23. Code 34 is the
sentinel. All 25 remaining kinds have creation examples and state models.
In the table, sizes are bytes. Capacity is positive unless specified.

| Codes and kinds | Executable observation and boundary |
| --- | --- |
| 3 [PROG_ARRAY][array] | Four-byte index and FD, ANY only. Sparse resolved program IDs, lookup and removal. No tail-call transfer. |
| 4 PERF_EVENT_ARRAY, 8 CGROUP_ARRAY | Same FD slot updates. Syscall lookup returns ENOTSUPP. PRESERVE_ELEMS (2048) accepted only on 4. Event delivery, membership and file release are external. |
| 7 [STACK_TRACE][trace] | Four-byte ID. Value holds raw 8-byte IPs or 32-byte build-ID frames (STACK_BUILD_ID, 32). `Trace.getId`, zero-padded extract, lookup-and-delete, delete and ordered enumeration. Ordinary update fails. |
| 9 [LRU_HASH][hash], 10 LRU_PERCPU_HASH | Nonempty keys and values. Shared key order, packed userspace slots on 10. `Lru.helper` supports lookup/update/delete and explicit CPU lookup on 10. Two replacement profiles below. |
| 11 [LPM_TRIE][trie] | NO_PREALLOC (1), 5–260 byte key. LE u32 bit count, MSB-first data, including zero and partial-byte prefixes. Lookup chooses the longest match. Flags and deletion use exact significant bits. Full insertion returns ENOSPC. Left/right/parent enumeration retains stored trailing bytes. |
| 14 [DEVMAP][dev], 25 DEVMAP_HASH | Four-byte key and ifindex with optional second word for a positive program FD on input and ID on output. Array NOEXIST fails and index zero in the value clears a slot. Hash forbids zero ifindex and allows EXIST to insert a missing key in v6.18. |
| 15 [SOCKMAP][sock], 18 SOCKHASH, 20 [REUSEPORT_SOCKARRAY][reuse] | Indexed slots or arbitrary 1–512 byte hash keys on 18. FD inputs of width 4 or 8. Lookup needs width 8 for the cookie. Presence flags and deletion. Socket eligibility and attachments external. |
| 16 [CPUMAP][cpu] | Four-byte CPU index, queue size up to 16384 and optional program FD/ID. Zero size clears the slot. NOEXIST fails. No queue service. |
| 17 [XSKMAP][xsk] | Four-byte slot and FD. Same-object update is idempotent even for NOEXIST. Syscall lookup returns EOPNOTSUPP. |
| 19 [CGROUP_STORAGE_DEPRECATED][attached], 21 PERCPU_CGROUP_STORAGE_DEPRECATED | Capacity zero. Inode ID alone (8) or with attach type and ignored padding (16). `Storage.attach` creates a zero buffer. Userspace replaces existing values with ANY/EXIST. `Storage.current` observes helper 81 and selects a lane on 21. Last detach is external. No next-key model. |
| 24 [SK_STORAGE][sk], 28 [INODE_STORAGE][inode], 29 [TASK_STORAGE][task], 32 [CGRP_STORAGE][cgrp] | [Owner-local storage][local] with capacity zero, NO_PREALLOC and four-byte socket/file/pidfd/cgroup FD key respectively. Aliases share a value. `Storage.get` and `delete` model helper pairs 107/108, 145/146, 156/157 and 210/211. CREATE (1) on a miss uses supplied or zero bytes. No cloning, recursive access or owner destruction. |
| 26 [STRUCT_OPS][ops] | One slot. Opaque validated value, INIT → INUSE → TOBEFREE, or INIT → READY with LINK (8192). No synthesized lookup bytes, link operations or callback execution. |
| 27 [RINGBUF][ring], 31 USER_RINGBUF | Key and value sizes zero. Capacity in bytes, page aligned and a power of two. Producer-specific reservation, commit and consumption below. |
| 30 [BLOOM_FILTER][bloom] | Keyless, nonempty value. Push/peek (87/89), ANY only. Syscall lookup reads the candidate value and produces no copy out. No delete, pop or next key. |
| 33 [ARENA][arena] | Key and value sizes zero, MMAPABLE (1024). Capacity in pages. Aligned optional base in map_extra, range within one 4 GiB window. `Arena.claim` and `release` track relative page ownership only. No byte memory, VMA, JIT or fault model. |

## Operation profiles

* **LRU.** The default command interface uses exact recency. Helper hits
  promote, syscall reads leave order unchanged, and successful updates
  retain the most recent keys up to capacity. Linux uses reference bits
  and [batched reclamation][lru]. Alternatively, `Lru.reclaimUpdate`
  takes a userspace buffer and an externally justified list of victims.
  It removes them before testing presence and returns the residual state
  with any error. A missing allocation result denotes ENOMEM without
  reclamation. Per-CPU EXIST skips allocation. Neither profile predicts
  a kernel victim list.
* **Bloom and stack hashes.** `Jenkins.hash` uses wrapping u32 words and
  LE byte groups. On this platform [jhash and jhash2][jenkins] agree on
  whole words. Bloom uses seed plus probe index, ZERO_SEED (64) or the
  supplied seed, and map_extra 0 for five probes or 1–15 explicitly.
  Bit count rounds `7 * floor(entries * probes / 5)` up to a power of
  two between 64 and 2^32. The sparse list represents set bits.
  Capacity sizes the filter. Hits can be false positives.
* **Stack IDs.** Helper 27 takes externally collected kernel and user
  chains. Skip uses the low byte, USER_STACK is 256, FAST_STACK_CMP 512,
  REUSE_STACKID 1024. Hash raw IPs with seed zero and reduce modulo the
  rounded bucket count. The unrounded capacity bounds the node pool.
  Slow build-ID comparison needs a spare node. Supply user build-ID and
  offset resolution or use the IP fallback. No unwinding or symbol lookup.
* **References.** `Refs.redirect` models [XDP selection][redirect] (51)
  for 14, 16, 17 and 25. The low two bits specify fallback. Device maps
  also accept broadcast (8) and exclude-ingress (16). The result records
  intent and the action code. Packet delivery, socket redirects, program
  validation and transfer are excluded.
* **Rings.** `Ring.bpfReserve` (131) returns a ticket or NULL. Headers
  occupy 8 bytes and payloads round up to 8. The BPF producer requires
  used bytes strictly below capacity. [libbpf][libring] user reservations
  can fill capacity exactly. `Record.lenWord` exposes BUSY and DISCARD.
  `commit` submits (132) or discards (133) once, in any order.
  `consume` stops at a busy head. `output` (130) combines reservation
  and submit. `query` (134) observes size and positions. Notification
  intent follows adaptive, NO_WAKEUP and FORCE_WAKEUP rules.
  `userDrain` (209) stops on callback request, a busy head, a
  [size error][dynptr] or the [sample limit][limits]. Its delivered list
  excludes discards. Positions are unbounded and offsets wrap. Assume
  well-formed records and no machine counter overflow. No shared-memory
  ordering, polling, competing consumers or dynptr reservation helpers.

## Verification

[Thms](../../../Silmaril/Machine/BPF/SpecialMaps/Thms.lean) includes
zero-padded command equivalence via `Maps.attr_padded_roundtrip`, LRU
bounds and read preservation, longest-match optimality and absence,
Bloom monotonicity and push/peek, stack-ID presence, stable storage
initialization, program-slot observation and arena release. Ring validity
combines contiguous tickets with a capacity bound. Reserve, commit and
consume preserve it. Commit clears BUSY for that ticket, and a busy head
blocks consumption.

```sh
lake --wfail build +Silmaril.Machine.BPF.SpecialMaps.Tests
lake env leanchecker -v Silmaril.Machine.BPF.SpecialMaps Silmaril.Proofs.Machine.BPF.SpecialMaps
```

[Tests](../../../Silmaril/Machine/BPF/SpecialMaps/Tests.lean) uses kernel
reduction. To reproduce its 35 hash vectors on a little-endian host,
save the pinned [Jenkins header][jenkins] as `jhash.h` and the following
fixture as `oracle.c` outside the checkout. It makes no BPF calls.

```sh
sed '/^#include <linux\//d' jhash.h > hash.h
cc -Wall -Werror oracle.c -o oracle
./oracle | sha256sum
```

The output SHA-256 is
`06f5c54d089109e5fedf2fa6d53ab800181ac954231e296504d89236e1340e2e`.
The header SHA-256 is
`573b1cf1b1035fffbb978a4733ef862928f18db483504f52ac04d2f29dd95a47`.
The [UAPI][uapi] SHA-256 is
`49628b45af2056037022909e72d8a09487f0e1cf0c8d0e51c3e0de89ae62aa03`.

```c
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef uint32_t u32;
typedef uint8_t u8;
#define fallthrough __attribute__((fallthrough))
static u32 rol32(u32 x, int n) { return (x << n) | (x >> (32 - n)); }
static u32 get_unaligned(const void *p) { u32 x; memcpy(&x,p,4); return x; }
#include "hash.h"
int main(void) {
    u32 w[7];
    for (int i=0; i<28; i++) ((u8 *)w)[i]=i;
    for (int n=0; n<=28; n++) {
        u32 h = jhash(w,n,0xfffffff0u);
        if (n%4==0 && h!=jhash2(w,n/4,0xfffffff0u)) return 1;
        printf("%08x\n",h);
    }
    for (u32 i=0;i<6;i++) {
        u32 ip[2] = {i,0};
        printf("%08x\n",jhash2(ip,2,0));
    }
}
```

[uapi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h
[sys]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/syscall.c
[array]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arraymap.c
[trace]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/stackmap.c
[hash]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/hashtab.c
[trie]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/lpm_trie.c
[dev]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/devmap.c
[sock]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/sock_map.c
[reuse]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/reuseport_array.c
[cpu]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/cpumap.c
[xsk]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/xdp/xskmap.c
[attached]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/local_storage.c
[sk]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/bpf_sk_storage.c
[inode]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_inode_storage.c
[task]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_task_storage.c
[cgrp]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_cgrp_storage.c
[local]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_local_storage.c
[ops]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_struct_ops.c
[ring]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/ringbuf.c
[bloom]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bloom_filter.c
[arena]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arena.c
[lru]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_lru_list.c
[jenkins]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/jhash.h
[redirect]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/filter.h
[libring]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/ringbuf.c
[dynptr]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/helpers.c
[limits]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/bpf.h
