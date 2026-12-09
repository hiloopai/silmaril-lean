# Linux BPF tail calls

[Tail.Defs](../../../Silmaril/Machine/BPF/Tail/Defs.lean) runs chains of
[Extended](Extended.md) programs. [Tail.Thms](../../../Silmaril/Machine/BPF/Tail/Thms.lean)
exposes the proofs in `Silmaril.Machine.BPF.Tail`. The inputs are already
loaded programs and a fixed snapshot of their program arrays. Execution is
pure and sequential.

## Invocation and dispatch

* `Platform n σ` supplies images indexed by `Fin n`, a resolver from 64-bit
  map handles to `ProgArray n`, the original context address and an admission
  predicate. Each image has its own instruction list and relocation
  configuration. Use the [ISA decoder](ISA.md) before constructing images
  from bytes.
* `ProgArray.ofSpec? spec owner slot` accepts the [Maps](Maps.md) declaration
  for a [program array][kind] with positive capacity, four-byte key and
  value, and zero flags. Supply the resolved image index or `none` for each
  slot. Bounds on slots and targets are part of their types. Handles and
  indices into the loaded images are model identities, distinct from FDs,
  kernel pointers and public program IDs.
* `invoke platform driver fuel entry world` starts with both counts zero.
  The result is a cursor and an Extended run result. To resume on exhaustion,
  use `run platform shiftedDriver moreFuel cursor result.state` with the
  same platform. Shift driver time by the fuel already consumed. The budget
  lives outside the world that ordinary helpers can replace.
* `step` intercepts static [helper ID 12][id] before any oracle can answer.
  `step_tail` and `step_ordinary` characterize this split. Local calls,
  other helpers and kfuncs (including BTF ID 12) retain Extended semantics.
  `Follows` checks permitted ordinary replies on the path. `Run` quantifies
  over drivers satisfying it, even for a partial environment.

[RFC 9669 §4.3.1][rfc] specifies the static-ID call encoding. The meaning of
ID 12 is Linux-specific. Linux [rewrites the helper call][rewrite] into an
internal tail-call opcode. This model dispatches the original instruction
directly. One step covers the attempt, including entry to a new image.

## Transfers and misses

R1 must equal the invocation's context, R2 must resolve to a compatible
array, and the low 32 bits of R3 select an unsigned slot. After admission,
the following table gives the increment to `Cursor.charged`. The limit
is [33][limit]. `Cursor.jumps` increases only on a successful transfer.

| Condition | [Interpreter][interp] | [x86-64 indirect JIT][x86] | Next instruction |
| --- | ---: | ---: | --- |
| Index ≥ capacity or count ≥ 33 | 0 | 0 | Caller PC + 1 |
| In range, budget available, empty slot | 1 | 0 | Caller PC + 1 |
| In range, budget available, compatible target | 1 | 1 | Target PC 0 |

The interpreter increments before reading the slot. The x86-64 indirect
path increments after the null check. `Owner.engine` selects this accounting
rule only. Cycles and self-transfers are allowed. An invocation can enter
34 programs counting the initial entry and repeated visits. Ordinary loops
can still exhaust fuel.

The model tracks **readable values**. On transfer, `Extended.initial`
reuses the first frame address, makes its bytes unreadable and hides the
rest of the reserved stack. Only R1 and R10 are initialized. The packet,
shared metadata and memory outside the stack survive. There is no saved
return PC. The target's exit ends the chain. On a miss the stack, world
and R6–R10 survive. R0–R5 become unreadable. The [UAPI prose][uapi] lists
a numeric return convention, but Linux declares [RET_VOID][proto] and its
verifier [invalidates][void] the [caller-saved registers][saved]. The model
provides no errno or readable R0 on a miss. It makes no claim about erasure
of physical register or stack contents.

## Admission boundary

`arguments` requires readable arguments, an empty local call stack, a
matching context and array owner, and `platform.admit active state = true`.
A populated slot must also match the array owner. An unreadable argument
gives an Extended register fault. A failed platform check stops with
`.rejected .external` in the pre-state. This models an input outside the
profile. Neither fault is a Linux miss or a predicted verifier verdict.

Owners compare an exact [Programs.Hook](Programs.md), raw expected attach
attribute, engine and XDP fragment flag. Hook equality implies the same
program type, context and return contract. It can exclude pairs Linux would
accept. The model checks compatibility on use. Linux checks ownership
during [program selection][owner] and [array population][populate].

For a Linux interpretation, the provider must supply a valid snapshot,
consistent image configurations and a context outside the reserved stack.
The admission predicate and external environment must enforce pointer
provenance (including a constant map pointer), helper availability, and
absence of outstanding resources. Word equality alone cannot establish
these facts. Assume matching attachment prototypes and cgroup storage
where required, no kprobe override, and no device-bound, EXT or extended
targets. See the [map and subprogram checks][checks] and [resource check][resources].
Local calls remain available between attempts. Transfers with an active
local caller, Linux stack-depth eligibility, array mutation, loader and
verifier implementation, native code, and concurrent execution are outside
this model.

## Guarantees and checks

* `arguments_ok`, `tailCall_miss`, `tailCall_empty` and `tailCall_transfer`
  describe the helper contract. `entry_regs`, `entry_frame` and `entry_memory`
  characterize target visibility.
* `step_effect` classifies every cursor change. `run_owner` preserves the
  entry owner. `run_bounded` and `Run_bounded` preserve
  `jumps ≤ charged ≤ 33`. `invoke_bound` gives the unconditional bound
  from entry for any fuel and driver.
* `run_no_tail` and `Run_no_tail` give exact executable and relational
  conservativity when the entry image lacks static helper 12. They include
  all terminal and suspended states, with no restrictions on other images.

[Kernel-checked vectors](../../../Silmaril/Machine/BPF/Tail/Tests.lean)
exercise the wire encoding, declaration checks, cross-program transfer,
frame visibility, both miss costs, a retry at count 32, a cycle attaining
33 transfers, rejected inputs, per-image relocation and driver time.

```sh
lake build --wfail +Silmaril.Machine.BPF.Tail.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.Tail.Tests
```

Linux references use v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.
The declaration subset follows the [array][alloc] and [FD-array][fdalloc]
size checks.

[rfc]: https://www.rfc-editor.org/rfc/rfc9669.html#section-4.3.1
[kind]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L980-L985
[id]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L5883
[uapi]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L2122-L2151
[limit]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/bpf.h#L2103
[interp]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/core.c#L2011-L2039
[proto]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/core.c#L3001-L3010
[owner]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/core.c#L2343-L2438
[x86]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/arch/x86/net/bpf_jit_comp.c#L734-L769
[alloc]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arraymap.c#L53-L64
[fdalloc]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arraymap.c#L842-L851
[populate]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/arraymap.c#L954-L985
[checks]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L10063-L10070
[saved]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L2129-L2132
[void]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L11683-L11703
[rewrite]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L22379-L22395
[resources]: https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L11533-L11537
