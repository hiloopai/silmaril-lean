# Running translated classic filters on the socket host

[Translation](Translation.md) takes the packet length in R1.
[Host.socketFilter](Host.md) starts R1 at the address of the socket context.
SocketBridge puts a single eBPF instruction in front of the original compiler
output. Its little-endian slot is `61 11 00 00 00 00 00 00`.

```text
r1 = *(u32 *)(r1 + 0)
w9 = w1
w0 = 0
w7 = 0
```

The first instruction reads the program-visible `__sk_buff.len` and
zero-extends it into R1. The next three are Translation's existing
prologue. The entire suffix, including branch displacements, is unchanged.

## Domain and observation

Import [SocketBridge.Defs](../../../Silmaril/Machine/BPF/SocketBridge/Defs.lean)
for execution and [SocketBridge.Thms](../../../Silmaril/Machine/BPF/SocketBridge/Thms.lean)
for the following results in `Silmaril.Machine.BPF.SocketBridge`.

| API | Guarantee |
| --- | --- |
| `compile p`, `compile_iff` | Accept exactly the programs passing `Classic.verify p.toArray` with no ABS, IND or MSH, even in unreachable code. Return `readLength :: Translation.emit p`. |
| `compileBytes src bs`, `compileBytes_iff` | Strictly decode classic slots in either source byte order. Compile and encode in Host's little-endian order. Reject malformed or noncanonical records. |
| `prefix_bytes`, `well_formed` | Identify the literal prefix and show representability in both ISA profiles with any feature switches, including all disabled. |
| `compile_correct` | Run the encoded program on any socket host whose store passes `Host.storeOK` and whose field at offset 0 equals the classic length word. |
| `compile_correct_initial`, `runBytes_correct` | Use `Programs.SocketFilter.initial (lengthWord e) uid` for any classic environment and UID. The byte theorem also identifies both decodings and proves acceptance by `Classic.checkBytes`. |

Use fuel at least `budget p.length` (4 + 6 × source instruction count).
`Agrees` guarantees that the classic evaluation halts and
`Host.runBytes Host.socketFilter` succeeds. Its exit word is the
zero-extended classic value. Zero yields `drop`, including a classic
zero-divisor drop. A positive value yields `capture` with that limit.
The host state is unchanged and the entire event list is one four-byte read
at offset zero with the matching scalar. The context must supply this field
even if the filter never uses LEN. `lengthWord e` is the packet size modulo
2³², as in classic LEN. No restriction on header metadata is needed.

## Why the extra slot works

The [entry proof](../../../Silmaril/Proofs/Machine/BPF/SocketBridge/Entry.lean)
reassembles the four installed bytes and checks Host's read observation and
replay. The [body proof](../../../Silmaril/Proofs/Machine/BPF/SocketBridge/Body.lean)
shifts the VM program counter by one and clears the unused packet buffer.
Every successfully fetched instruction still executes at the shifted slot.
All body memory accesses are silent four-byte scratch operations in the first
stack frame. The [composition](../../../Silmaril/Proofs/Machine/BPF/SocketBridge/Correctness.lean)
uses `Translation.compile_correct` and `Host.runBytes_encode`. It requires
no premise that Host execution succeeds.

## Limits

- Host disables legacy packet loads at decode. The adapter supplies no packet
  bytes, header-relative reads or ancillary selectors. It does not implement
  [PlatformTranslation](PlatformTranslation.md)'s external reader. That
  contract needs terminating replies on failed reads, which Host's regular
  scalar call interface does not provide.
- This is the modeled Linux v6.18 socket hook with aligned little-endian
  memory. The context address `0x10000` is a model choice. Host checks field
  accesses by effective address. The proof does not establish pointer
  provenance, Linux verifier acceptance, kernel attachment, JIT behavior or
  equivalence to Linux's native conversion. R1 loses the pointer after the
  read. RFC 9669 specifies the instruction encoding. Linux defines the context ABI.
- The verdict precedes the caller's minimum-length policy, trimming and
  delivery. The proof does not equate classic and eBPF final machine states.

## Checking

```sh
lake build --wfail +Silmaril.Machine.BPF.SocketBridge.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.SocketBridge.Tests
```

[Tests](../../../Silmaril/Machine/BPF/SocketBridge/Tests.lean) gives independent
big-endian classic and little-endian eBPF bytes for a filter that drops
lengths below three and returns the length otherwise. `gate_classic` and
`gate_agrees` cover every packet. On an empty packet the unadapted bytes
return `capture 65536` without a read, because R9 receives the context
address. The adapted bytes return `drop`. Other vectors exercise the boundary,
the maximum 32-bit length, scratch slot 15, division by zero, rejection,
missing or oversized length fields and insufficient fuel.

## Public references

- Linux v6.18 at `7d0a66e4bb9081d75c82ec4957c50034cb0ea449` defines
  [classic records](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/filter.h),
  [eBPF slots](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L80-L87) and
  [the first field of __sk_buff](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h#L6301-L6309).
  The kernel [converts the length access](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c#L9658-L9663)
  and [interprets the filter return](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c#L165-L173).
- RFC 9669 specifies [basic slots](https://www.rfc-editor.org/rfc/rfc9669.html#section-3.1),
  [jumps](https://www.rfc-editor.org/rfc/rfc9669.html#section-4.3)
  and [regular loads](https://www.rfc-editor.org/rfc/rfc9669.html#section-5.1).
