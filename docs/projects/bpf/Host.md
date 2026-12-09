# Executing BPF programs with a Linux host

[Host.Defs](../../../Silmaril/Machine/BPF/Host/Defs.lean) connects the
[ISA wire codec](ISA.md), the [Extended VM](Extended.md) and the
[Programs hook model](Programs.md). It uses only Lean core and those topics.
It runs one finite invocation with a caller-supplied fuel bound.

## Entry points

In `Silmaril.Machine.BPF.Host`, use `runBytes adapter bytes fuel host` for
Linux v6.18 little-endian bytecode or `run adapter code fuel host` for
`ISA.Extended.Concrete` instructions. Both check the instruction profile and
layout before execution. `Result` contains the final VM and host states, the
ordered Programs events, the 64-bit exit word and the hook-specific verdict.
Errors distinguish encoding, layout, VM faults, unsupported observations, fuel
exhaustion and out-of-profile returns. A defined packet drop is a verdict.

An `Adapter α` pairs a Programs profile and pure handler with a call signature
resolver and an fd-array lookup. Any Programs hook can use this interface.
`xdp`, `socketFilter` and `fentry` implement the three Programs examples.
For example, the following wire program reads the ingress interface index,
calls helper 23 with that index and zero flags, then returns its result.

```text
61 11 0c 00 00 00 00 00
b7 02 00 00 00 00 00 00
85 00 00 00 17 00 00 00
95 00 00 00 00 00 00 00
```

With `Programs.Xdp.initial 64 7 0` and four steps the host records pending
index 7 and the caller sees `XDP_REDIRECT`. No packet delivery is simulated.

## Context and calls

* [Context](../../../Silmaril/Machine/BPF/Host/Context.lean) places the selected
  whole fields in a 64 KiB interval at address `0x10000`. R1 starts there.
  R10 and stack frames follow Extended. The schema must be aligned, in range
  and disjoint. Static layouts are the non-offloaded x86-64 subsets in Programs.
  The host supplies target-specific schemas and values. Missing values cannot be
  read. A writable slot can be initialized by a full store.
* Field accesses are identified by effective address, including through register
  aliases. The observer checks loads against the actual destination register.
  Stores use the truncated value read back from VM memory. Programs checks
  the event and updates the host store before the next instruction. Stack
  accesses remain internal. Narrow, signed or cross-field context accesses
  fail, including ones the byte-level VM alone could execute.
* References with token less than 2³¹ encode as 2³¹ plus the token, in an
  unmapped interval. This convention supports comparisons and differences
  such as XDP packet length. It does not represent real addresses, nullability,
  pointer provenance or access to packet data and other referents.
* [Calls](../../../Silmaril/Machine/BPF/Host/Calls.lean) preserves the ISA's
  helper/kfunc distinction. A helper immediate converts to its unsigned number.
  A kfunc requires a nonnegative module index, an explicit object/version
  binding even at index zero, and a nonzero 32-bit BTF ID. Programs applies
  its grant and configuration checks. A signature must independently exist.
  R1–R5 supply scalar arguments and optionally a required leading context
  pointer. Only that pointer is implicit in the Programs event.
* A regular scalar return reinstalls the handler's context, preserves memory
  outside it, puts the result in R0 and follows Extended's register clobber
  convention. Replay reevaluates the pure handler to validate the observed
  result. This interface assumes deterministic, side-effect-free Lean functions
  whose returned state describes effects. It is unsuitable for direct I/O.

Local calls and wide literals are enabled. Relocations, legacy packet loads
and atomics reject at decode, including in unreachable code. Executed calls
without bindings, invalid arguments, unsupported results or unencodable context
updates fail. The host assumes accurate configuration, BTF identities, scalar
signatures and enabled targets. There is no inference of pointer types, kernel
attachment, map or packet memory, tail-call transfer, async execution, program
composition or verifier acceptance.

## Refinement and checks

[Host.Thms](../../../Silmaril/Machine/BPF/Host/Thms.lean) exposes the following
guarantees for **successful** runs.

* `runBytes_sound` identifies the decoded program. Extended's executable
  `runBytes` reaches the same final VM state and exit word with the stated
  driver and fuel. The same transcript, word, final host state and verdict
  satisfy `Programs.Invocation` for the concrete handler.
* `driver` specifies the time-indexed oracle by reconstructing earlier
  monitored steps. The executable loop computes the schedule incrementally.
  `runBytes_encode` relates structured and wire execution for well-formed code.
* `runBytes_projects` preserves the transcript and verdict with only context
  or only permissions observable. `runBytes_simulates` transports the run
  across any forward simulation of the concrete Programs handler.
* `read_binds`, `write_binds`, `call_binds` and `reply_binds` identify actual
  addresses, register values, stored bytes and resolved handler effects.
  `install_frame` shows the refresh preserves other memory. The XDP and
  socket length invariants lift to wire execution.

These results give a one-way refinement of the two Lean models. The VM can
execute accesses outside the Host profile, while abstract Programs transcripts
need not be realizable by a given bytecode program. No correspondence with
Linux execution, termination for arbitrary code or full bytewise state
invariant is claimed.

[Checks](../../../Silmaril/Machine/BPF/Host/Checks.lean) exercises every hook
with a field read and local return. Dynamic targets use a sample schema.
Further vectors cover branching on XDP length, redirect, socket control words,
fentry and a synthetic kfunc that changes a field while preserving stack data.
Negative vectors cover permissions, widths, bindings, fuel and decoding.

```sh
lake build --wfail +Silmaril.Machine.BPF.Host.Checks
lake env leanchecker --fresh Silmaril.Machine.BPF.Host.Checks
```

## Public references

[RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html) defines instruction
encoding and semantics. The selected Linux v6.18 profile follows the
[UAPI](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h),
[call resolution](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c),
[network contexts and helpers](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c)
and [tracing helpers](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/trace/bpf_trace.c).
The addresses, reference encoding and finite observer are modeling choices.
