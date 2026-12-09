# BPF loops in Linux v6.18

Import [Defs](../../../Silmaril/Machine/BPF/Loops/Defs.lean) for execution or
[Thms](../../../Silmaril/Machine/BPF/Loops/Thms.lean) for the public contracts.
Both use the namespace `Silmaril.Machine.BPF.Loops`. The only library
dependency is Lean's `Init`. From the repository root, check the full topic,
including [computed vectors](../../../Silmaril/Machine/BPF/Loops/Tests.lean),
with the pinned toolchain.

```sh
lake build --wfail +Silmaril.Machine.BPF.Loops.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.Loops.Tests
```

## Observation and scope

A body is a total transition on state chosen by the caller. The state can
include a VM, callback context, map store or event log. A run observes the
visit count, final state and whether the body requested a stop. Helpers expose
just the signed return value and final state. The models assume terminating
callbacks and well-typed arguments. They make no claim about verifier
acceptance, path complexity, compilation, memory safety or instruction cost.
The correspondence theorems compare Lean models. There is no C, bytecode or
live kernel execution in the tests.

[RFC 9669 §§4.3–4.3.1](https://www.rfc-editor.org/rfc/rfc9669.html#section-4.3)
describes jumps and calls. The helper numbers, kfuncs, limits and macros below
are Linux-specific. The [BPF loops guide](https://docs.ebpf.io/linux/concepts/loops/)
provides the motivating examples. The contracts use the pinned kernel sources
below.

## Counted loops and helpers

- `counted_unroll` equates a decreasing trip count with a straight-line
  sequence of consecutive indices. `walk_append` composes two such sequences
  and skips the second after a stop. `walk_counts` includes the stopping
  visit and gives the exact count on exhaustion. This captures the semantics
  intended by full unrolling, without modeling a compiler pragma.
- `guarded` permits a state-dependent guard and back edge. A false guard
  costs one test and zero body visits. Running out of test fuel gives `none`.
  `guarded_total` needs a natural rank decreasing on continuation only.
  `guarded_safe` and `walk_invariant` require preservation by the body.
- `bpfLoop` (181) takes a u32 count and u64 flags. Nonzero flags return
  −EINVAL (−22) before the count check. Counts above 2²³ return −E2BIG (−7).
  Both failures preserve state. `bpfLoop_unroll` supplies the zero-based u64
  indices and `bpfLoop_bound` bounds the result. Both helpers use callback
  codes 0 and 1 only. The context can model a stack reference or NULL.
- `bpfForEachMapElem` (164) takes a map identity and a finite, ordered
  stream of key/value pairs. Nonzero flags return −EINVAL. Supply ascending
  indices for ARRAY/PERCPU_ARRAY, the observed traversal for HASH/PERCPU_HASH
  and LRU_HASH/LRU_PERCPU_HASH, and current-CPU values for per-CPU maps.
  Values may be handles resolved against the threaded state. The caller
  supplies a supported map and a stream whose count fits the implementation
  counter. No hash ordering, concurrent mutation, uniqueness, pointer
  validity or availability on other map types is inferred.

## Open-coded iterators

`Slot.new`, `Slot.next` and `Slot.destroy` model a single slot of a fixed
family. An invalid operation returns outer `none`. A valid NULL result
drains the slot and stays NULL until destruction. Even a failed constructor
creates an empty live iterator. `drive` calls destroy at NULL or break.
`forEach_scope` proves that starting free, constructing and driving a finite
cursor gives exactly the macro result and a free slot. A second destroy
without a new constructor fails.

`drive_safe` needs an invariant for successful runs. `drive_total` instead
uses a rank decreasing on each yield and enough fuel for the last NULL.
`no_progress` exhibits an identity body and an inexhaustible source for which
no finite fuel suffices. `cursor_decreases` and `drive_view` discharge the
progress and stream correspondence obligations for the finite profiles.

| Constructor | Modeled behavior |
| --- | --- |
| `numNew` | Signed i32 endpoints. Reversed range gives −EINVAL, widened width above 2²³ gives −E2BIG, equal endpoints succeed. `num_mem` characterizes the half-open range. `num_scope` proves agreement with `numInit`/`numPull` using wrapping i32 predecessor and successor, including at INT_MIN. |
| `bitsNew` | Copied logical u64 words. Zero words gives −EINVAL, above 511 gives −E2BIG. Membership and strict ordering characterize the set-bit positions. Assumes a non-NULL source, successful size-dependent allocation and copy, and normalized word order. |
| `taskNew` | Finite stable task chains starting at init_task for all processes (0) or all threads (1). Process threads (2) starts at the supplied task and follows its remaining chain. Missing target for 2 or unknown flags give −EINVAL. |

`bpfForEach` models libbpf's scope and ignores the constructor return code.
`bpfFor` uses stable, side-effect-free signed bounds and a signed loop
variable that represents each returned value. By `num_mem` the extra macro
bounds test always succeeds on yields. `bpfRepeat` starts at zero and hides
the index. Stack layout, pointer lifetimes, reference tracking, locks,
allocation/copy failures and other kfunc families are outside these profiles.

## Iterator programs

`Session.start` and `tick` model logical show/stop calls for a task-style
seq_file target. The caller supplies the session ID and stable object stream.
An accepted show emits bytes and advances. A retry (program return 1) gives
−EAGAIN (−11), discards that show's bytes, preserves the position and keeps
other program effects. The final NULL call uses the last sequence number
(zero for an empty stream), ignores its return code and may emit a trailer.
Further ticks have no effects.

`tick_progress` distinguishes advancement from retry. `attempts_finish`
proves completion with enough attempts when object callbacks accept.
`attempts_retry` shows that a finite object stream alone cannot guarantee
completion. This profile assumes successful reads without overflow, skips
or changes of target. It abstracts away file attachment, buffering, read
boundaries and limits, and the scheduling of retries. The return code
describes one logical operation. System call byte counts are outside this profile.

## Pinned sources

Linux v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.

- [Map UAPI][map-api], [loop UAPI][loop-api], [helper numbers][ids],
  [iteration limit][limit] and [generic errno values][errno].
- [Helper dispatch, loop and numeric operations][loop], [array traversal][array],
  [hash traversal][hash] and [callback result ranges][callback].
- [Iterator contract][contract], [libbpf macros][macros], [bits][bits]
  and [task chains][tasks].
- [seq_file reads][seq], [metadata and retry][retry] and [task show/stop][stop].

[map-api]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L5184-L5210
[loop-api]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L5435-L5458
[ids]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L6035-L6052
[limit]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/bpf.h#L2109
[errno]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/asm-generic/errno-base.h#L1-L30
[loop]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_iter.c#L724-L840
[array]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arraymap.c#L738-L771
[hash]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/hashtab.c#L2163-L2216
[callback]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L10757-L10790
[contract]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/Documentation/bpf/bpf_iterators.rst#L30-L113
[macros]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/bpf_helpers.h#L348-L447
[bits]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/helpers.c#L3099-L3245
[tasks]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/task_iter.c#L954-L1029
[seq]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_iter.c#L43-L237
[retry]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/bpf_iter.c#L672-L721
[stop]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/task_iter.c#L175-L203
