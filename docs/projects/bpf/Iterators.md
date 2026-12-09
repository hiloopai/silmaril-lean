# BPF iterator contracts in Linux v6.18

Import [Defs](../../../Silmaril/Machine/BPF/Iterators/Defs.lean) for executable
models or [Thms](../../../Silmaril/Machine/BPF/Iterators/Thms.lean) for the
public proofs. Both use `Silmaril.Machine.BPF.Iterators` and build on
[Loops](Loops.md) and Lean's Init. Check the [vectors](../../../Silmaril/Machine/BPF/Iterators/Tests.lean)
from the repository root with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Machine.BPF.Iterators.Tests +Silmaril.Machine.BPF.Loops.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.Iterators.Tests
```

[RFC 9669 §4.3.1](https://www.rfc-editor.org/rfc/rfc9669.html#section-4.3.1)
describes calls. The families, return codes, callback conventions and
configuration switches here are specific to [Linux v6.18][linux].
The proofs relate executable Lean models. They establish no refinement from C,
runtime availability, verifier acceptance, scheduling or pointer safety.

## Scope and lifetime

A `Snapshot α` consists of a `Loops.Created α`, a family, a scope lease and
an item-specific hold. Objects are values or handles, in source traversal
order. Use a fixed snapshot for the entire slot lifetime. `init` checks the
selected build and context conditions and requires a free slot. Outer `none`
means outside this profile. A constructor errno is a valid result with an
initialized, empty slot. Destroy is due even then.

`next` models direct calls on an initialized position. The hold on the
previous item ends at the next call or destruction. `next_held` identifies
the new hold, including its absence at NULL. `destroy` reports the lease and
remaining hold to release and returns a free slot. `destroy_slot` agrees
with the Loops slot operation, `destroy_once` rules out repeated release and
`drained_lease` keeps scope cleanup due after NULL. The observations are at
call boundaries. Lock acquisition, release and reference transfer within
one call are atomic abstractions. There is no model of lock contention
beyond the explicit inputs, lock ordering or completion of deferred work.

The [documented contract][iter] expects sticky NULL. In the pinned CSS,
DSQ and DMA-buffer implementations, exhaustion also restores the starting
position. `direct_restart` records this for stable snapshots. `pull` and
`Loops.Slot.next` observe only through first NULL. `snapshot_scope` proves
that with size plus one calls available, driving from `init` yields exactly
`Loops.bpfForEach` and frees the slot, including on break. The rank is the
unvisited size. `drive_snapshot` also covers a partially consumed position.

`Snapshot.changing` permits replacing the suffix after a yield.
`changing_decreases` gives the premise of `Loops.drive_total` when those
updates never increase suffix size. `replenished` shows why finite lists at
each instant alone cannot guarantee completion. These results assume total
bodies and calls. They imply neither unique visits nor a global snapshot
of changing kernel data.

## Open-coded families

The [common registrations][common] and [sched_ext registrations][scx-reg]
supply nine production triples. The [selftest module][test-reg] supplies
one more. Family names below omit `bpf_iter_` and the operation suffix.
`Config` covers selected [build switches][build]. We assume successful
registration, a compatible program, valid arguments and well-formed
topologies. `Context.rcu` denotes uninterrupted ordinary RCU protection.
`sleepable` includes sleepable verifier state. `maySleep` excludes
non-sleeping regions throughout the scope. See [RCU context][rcu],
[slot validation][slots], [argument rules][args] and [sleep restrictions][sleep].

| Family and API | Constructor and traversal | Lifetime and assumptions |
| --- | --- | --- |
| [num][num] · `numNew` | Loops signed i32 half-open range, reversed −EINVAL, width above 2²³ −E2BIG. | See `Loops.num_scope` for wrapping cursor correspondence. |
| [bits][bits] · `bitsNew`, `bitsConfigured` | NULL or zero words −EINVAL, above 511 −E2BIG. One word bypasses allocation and maps copy failure to −EFAULT. Multiple words check size, allocation (−ENOMEM), then propagate the copy errno. | Normalized logical u64 words include the 32-bit big-endian half swap. Only successful heap copies retain storage. `bitsConfigured` takes the actual llist node size for the [4096-byte limit][alloc] and models [−EFAULT without BPF_EVENTS][probe]. `bits_agree` connects successful environmental inputs to Loops. |
| [task][tasks] · `taskNew` | Loops flags 0/1 traverse processes/threads from init_task. Flag 2 needs a supplied task chain. Other flags or absent target for 2 give −EINVAL. | Trusted nullable argument and RCU. Borrowed tasks. |
| [task_vma][vma] · `taskVmaNew` | Allocation −ENOMEM, missing mm −ENOENT, unavailable IRQ work or failed trylock −EBUSY, in that order. [VMA traversal][vma-next] starts at the containing or next interval. | Valid trusted or RCU-qualified task. Sorted disjoint nonempty half-open intervals, 64-bit addresses. Task reference, storage and mmap read lock persist to destroy. [IRQ-disabled unlock][irq] is deferred, or acquisition fails on PREEMPT_RT. |
| [css][css] · `cssNew` | [Orders][uapi] 2/3 traverse the subtree in [pre/post order][tree]. Order 4 visits start then parents. Others including 1 give −EINVAL. `css_orders` proves permutation with multiplicities. | CGROUPS, trusted start and RCU. Parents nearest first. Online/offline state may change. |
| [css_task][css-task] · `cssTaskNew` | [Flags][css-flags] 0/1/3 only, then allocation. Errors −EINVAL/−ENOMEM. Ordinary and migrating tasks precede dying tasks. Flag 0 skips dying tasks. Process modes require leaders and skip dying leaders without live threads. Flag 3 adds threaded sets after each domain. | CGROUPS, trusted CSS, [LSM, tracing iterator or sleepable context][allow]. Supply applicable subsystem or cgroup sets. [css_set_lock][members] protects individual advances. Iterator state includes set bookkeeping and holds the current task. |
| [scx_dsq][scx] · `scxDsqNew` | Missing scheduler −ENODEV, invalid [flags][rev] −EINVAL, absent user DSQ −ENOENT. Forward or reverse (65536), filtering by the captured u32 sequence. | SCHED_CLASS_EXT, RCU and a registered [hook][hooks]. Each next moves/unlinks the cursor under the DSQ raw spinlock. Break requires unlink. Tasks are borrowed. |
| [kmem_cache][cache] · `kmemCacheNew` | Always succeeds. Walk slab list from start sentinel. The supplied refcount is before acquisition. Only positive counts acquire a pin. | Sleepable triple. Under slab_mutex acquire next and release previous. At release count 1, request destruction after unlocking. `cache_roundtrip` assumes no intervening refcount change or overflow. An initially empty list leaves the C sentinel unchanged. |
| [dmabuf][dma] · `dmabufNew` | Always succeeds. Walk [global list][buffers] from the head, skipping failed file reference acquisitions. | DMA_SHARED_BUFFER, sleepable triple. List mutex covers each advance. Release the old reference on advance or the remaining one on break. |
| [testmod_seq][test] · `testmodSeqNew` | Negative signed count −EINVAL, otherwise repeat the s64 value. | Optional test module only. No production dependency. |

`dsq_mem` uses the exact [signed modular comparison][before].
`dsq_insert_invisible` proves that insertion of a filtered entry anywhere
preserves either order. Interpreting the comparison chronologically requires
sequence distances below half the u32 range. Removal, requeue, DSQ moves,
migration, changing references and address-space edits can change observations.
No progress result here relies on RCU freezing a list.

The related [helper 180][find] uses the same mmap lock policy without
iterator allocation. `findVma` closes over the task and stack context.
It invokes a total callback under the lock only on containment, discarding
its return code. `findVma_hit` characterizes a successful visit. A gap
returns −ENOENT even if the iterator would yield a later VMA.

## Iterator programs

`Target` covers all 18 registered seq_file targets. `Target.enabled`
models selected configuration gates, including built-in IPv6.
`Target.attachRc` checks registration and [sleepable attachment][attach].
Only the first seven targets below advertise BPF_ITER_RESCHED.
`taskSelect` and `cgroupSelect` check [link selectors][uapi] with supplied
resolvers. `mapAccessRc` checks [map kinds][kinds] and access sizes after
successful FD lookup, including aligned per-CPU capacity. Assume sizes fit
the kernel counters. The selectors are independent of the open-coded flags.

| Targets | Logical stream and callback behavior |
| --- | --- |
| [task, task_file, task_vma][task-seq] | Supply namespace-selected tasks, task/FD/file triples or task/VMA pairs after enumeration and target locking. |
| [cgroup][group-seq] | Includes SELF_ONLY. Dead objects silently consume positions. Nonzero return accepts output and terminates enumeration. The terminal callback runs after dropping the cgroup lock. A positive-index restart before completion returns −EOPNOTSUPP. |
| [dmabuf][dma], [kmem_cache][cache] | Only kmem_cache has a terminal callback. DMA-buffer start at positive index returns NULL. Slab restart rescans by index and can miss changed entries. |
| [ksym][ksym] | Terminal show retains the private kallsym iterator. Carry its fields in program state. |
| [bpf_map, bpf_map_elem][maps], [bpf_prog][prog], [bpf_link][link] | Object or [array][array]/[hash][hash] element stream. Map-element stop retains map identity. |
| [sockmap][sock], [bpf_sk_storage_map][storage] | Socket map/hash or socket local storage entries. Capture the attached map in the program. |
| [tcp][tcp], [udp][udp], [unix][unix], [netlink][netlink] | Start token suppressed and metadata decremented, including empty-stream wrap. Unhashed TCP, UDP and Unix sockets return SEQ_SKIP and reuse the number. |
| [ipv6_route][ipv6] | [Route callbacks][routes] with final NULL. |

`Target.start`, `tick` and `attempts` use Loops sessions and programs.
The caller supplies the stream, metadata, live predicate and context fields.
Terminal `none` signifies the stop phase. It need not clear every field of
the target context. For a [normal show][show], nonzero return requests
−EAGAIN, retaining program effects but discarding the bytes.
`target_agrees` relates ordinary callbacks to Loops. `target_progress`
separates progress from retry. `target_finish` proves completion with
sufficient attempts and accepting callbacks outside cgroup. Cgroup can
finish early regardless of the callback decision.

`boundedTick` models overflow with positive capacity and no previous
buffered output. `resume` covers positive-index read boundaries with
unvisited objects. A logical retry alone does not guarantee that a new read
can recover the object. [bpf_seq_read][read] also handles an eight-page
buffer, partial copies, a million-object budget, rescheduling, stop errors
and retries across reads. The model omits byte-level system calls, target
discovery, full FD/link lifetime, concrete network and map enumeration,
concurrent readers and mutation across read boundaries.

## Checking the inventory

In a Linux checkout at `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`, search
the whole tree, including conditional registrations and the test module.

```sh
git grep -nE 'KF_ITER_(NEW|NEXT|DESTROY)' -- '*.c'
git grep -n 'bpf_iter_reg_target(' -- '*.c'
git grep -n 'BPF_ITER_RESCHED' -- '*.c'
```

[linux]: https://github.com/torvalds/linux/tree/7d0a66e4bb9081d75c82ec4957c50034cb0ea449
[iter]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/Documentation/bpf/bpf_iterators.rst#L30-L111
[common]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/helpers.c#L4309-L4366
[scx-reg]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/sched/ext.c#L6743-L6804
[test-reg]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/testing/selftests/bpf/test_kmods/bpf_testmod.c#L687-L690
[build]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/Makefile#L9-L58
[rcu]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L5827-L5841
[slots]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L8759-L8812
[args]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L13133-L13217
[sleep]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L13860-L13970
[num]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_iter.c#L783-L840
[bits]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/helpers.c#L3099-L3245
[alloc]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/memalloc.c#L1008-L1016
[probe]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/bpf.h#L3203-L3214
[tasks]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/task_iter.c#L954-L1029
[vma]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/task_iter.c#L818-L879
[vma-next]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/mm.h#L925-L932
[irq]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/mmap_unlock_work.h#L16-L63
[css]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/cgroup_iter.c#L310-L357
[uapi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L116-L146
[tree]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/cgroup/cgroup.c#L4800-L4933
[css-task]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/task_iter.c#L896-L941
[css-flags]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/cgroup.h#L46-L48
[allow]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L13021-L13035
[members]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/cgroup/cgroup.c#L4959-L5220
[scx]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/sched/ext.c#L6073-L6184
[rev]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/sched/ext.c#L419-L431
[hooks]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/btf.c#L8671-L8689
[cache]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/kmem_cache_iter.c#L21-L234
[dma]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/dmabuf_iter.c#L9-L149
[buffers]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/drivers/dma-buf/dma-buf.c#L40-L125
[test]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/testing/selftests/bpf/test_kmods/bpf_testmod.c#L173-L206
[before]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/sched/ext.c#L190-L193
[find]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/task_iter.c#L751-L784
[attach]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_iter.c#L503-L551
[kinds]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L980-L1019
[task-seq]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/task_iter.c#L150-L747
[group-seq]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/cgroup_iter.c#L57-L220
[ksym]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/kallsyms.c#L755-L841
[maps]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/map_iter.c#L43-L191
[prog]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/prog_iter.c#L43-L104
[link]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/link_iter.c#L43-L104
[array]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arraymap.c#L644-L690
[hash]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/hashtab.c#L2071-L2118
[sock]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/sock_map.c#L1901-L1959
[storage]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/bpf_sk_storage.c#L795-L918
[tcp]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/ipv4/tcp_ipv4.c#L3032-L3407
[udp]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/ipv4/udp.c#L3623-L3699
[unix]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/unix/af_unix.c#L3640-L3811
[netlink]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/netlink/af_netlink.c#L2722-L2770
[ipv6]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/ipv6/route.c#L6913-L6918
[routes]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/ipv6/ip6_fib.c#L2754-L2803
[show]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_iter.c#L672-L721
[read]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_iter.c#L43-L238
