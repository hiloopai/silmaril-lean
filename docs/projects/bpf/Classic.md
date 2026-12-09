# Linux classic socket filters

The model targets the Linux **v6.18** socket-filter instruction set and the
arithmetic of the converted interpreter. [RFC 9669](https://www.rfc-editor.org/rfc/rfc9669)
specifies extended BPF. In particular, extended BPF's zero-divisor rules do
not describe classic socket-filter termination.

## Execution contract

Import [Classic.Defs](../../../Silmaril/Machine/BPF/Classic/Defs.lean).
In `Silmaril.Machine.BPF.Classic`, `Program` is an array of
`ISA.Classic.Insn`. `execute` acts on one instruction, `step` fetches at
`State.pc`, and `run p e fuel s` counts instructions including the last one.
`eval p e` starts at PC 0 with A and X zero and all 16 scratch cells unwritten.

For bytecode, `decodeBytes order bytes` reads eight-byte records using the
selected host byte order and `ISA.Classic.decodeLoose`. It rejects partial
records and unknown opcodes and ignores unused fields. The strict
`ISA.Classic.fromBytes` additionally requires canonical unused fields.
`checkBytes` returns a program only if decoding and verification succeed.
This rejection is separate from the outcomes of running a decoded program.

| Outcome | Meaning |
| --- | --- |
| `halt (ret v)` | A return value, including an explicit zero |
| `halt (drop reason)` | Early zero on packet load failure or division/remainder by zero in X |
| `ub fault` | No specified socket verdict for a bad PC, invalid operand or unwritten scratch read |
| `exhausted` | The caller of `run` supplied insufficient fuel |

`Halt.value` projects a defined halt to the 32-bit socket result. Zero rejects
the packet. Trimming, delivery and other effects in the caller are outside
the model. Faults diagnose executions outside the checked domain. Linux
rejects invalid programs before execution. An unchecked program can also
return without visiting an invalid instruction.

- All classic ALU operations use 32-bit words. Comparisons and quotient and
  remainder are unsigned. X shifts mask to five bits. Immediate shifts of
  32 or more and immediate zero divisors are invalid. Register overshifts
  can differ on JIT backends.
- JA and both conditional displacements count instructions after the branch.
  PC arithmetic uses natural numbers. Scratch indices must be below 16.
- Packet byte, halfword and word loads use network order. IND uses the low
  32 bits of K + X. MSH sets X to four times the low nibble and preserves A.
  Length excludes headroom.
- `Env` supplies the logical packet bytes, optional preceding bytes, and
  network and optional link header offsets relative to byte zero. A signed
  load offset selects packet, network or link coordinates. Missing headers
  or bytes cause an early drop. The flat byte model assumes a representable
  Linux length and header arithmetic without signed overflow. It abstracts
  away storage fragments, alignment, pointer arithmetic and helper failures
  other than missing bytes or headers.
- Only LD ABS dispatches the 16 `SKF_AD_*` selectors. Access width does not
  truncate an extension result. Unknown selectors in the reserved range are
  rejected. XOR uses A and X directly. IFINDEX and HATYPE with no device
  exit with the current A in the converted profile. `Env` supplies host-order
  metadata, Netlink helpers as functions of A and X, and CPU and random
  observations by PC. These pure inputs model results without implementing
  kernel helpers or assigning a distribution to random values.

## Verification contract

`analyze` checks lengths 1 through 4096 and computes a 16-bit scratch
requirement at each PC in reverse order. A load adds its bit. A store
removes its bit. A conditional takes the union of both successor masks.
Every successor must exist, so the last instruction must be a return.
All instructions undergo operand and target checks, including dead code.
RET carries the next mask when present because Linux's forward scratch scan
also carries initialization past returns. This edge is only in the analysis.
`verify` requires the entry mask to be zero.

Import [Classic.Thms](../../../Silmaril/Machine/BPF/Classic/Thms.lean).

- `analyze_size` and `analyze_at` expose the size bounds and local obligations.
- `verify_ready` establishes the entry invariant. `progress` proves in-bounds
  fetch and either a defined halt or a forward transition preserving `Ready`.
- `terminates` constructs an `Executes` derivation of at most `p.size - s.pc`
  instructions from any ready state. `run_of_executes` interprets the
  derivation with any sufficient fuel.
- `verify_sound` proves for **every** environment that `run` with exactly
  `p.size` fuel and `eval` give the same defined halt. A runtime drop is
  permitted. `packetLoad_bounds` bounds the entire byte range on success.
- `checkBytes_iff` and `checkBytes_sound` extend the checked entry and
  termination guarantees to byte streams.
- `step_forward` and `eval_ne_exhausted` hold even without verification.
  The extra unit of fuel in `eval` lets an unchecked program report a bad PC
  on falling off the end.

These theorems concern the Lean VM. There is no equivalence proof with
Linux's verifier, converter or JIT, no model of resource or attachment
failures, and no claim about seccomp, other classic dialects or extended BPF.

## Reproduce

Use the repository's pinned toolchain. The Classic modules use core Lean
and the public ISA definitions.

```sh
lake build --wfail +Silmaril.Machine.BPF.Classic.Thms +Silmaril.Machine.BPF.Classic.Tests
```

[Tests](../../../Silmaril/Machine/BPF/Classic/Tests.lean) contains kernel-checked
computations for both arms of a scratch join, rejected operands and targets,
dead code, arithmetic, unsigned comparisons, packet boundaries, MSH, and
all ancillary selectors. Literal byte streams exercise both host byte
orders, unused fields, malformed records, and a frame filter with three
outcomes (return 96, return 0, or an early drop on a short read).
No test requires a running kernel filter.

## Pinned public references

Linux v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.
Digests are SHA-256 of the source files.

| Source and relevant declarations | SHA-256 |
| --- | --- |
| [include/uapi/linux/bpf_common.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf_common.h) — opcodes and instruction limit | `adc9e87d1a335379ffe3658547635904cae6ccb8b7d1e578d0c25b50aa44db04` |
| [include/uapi/linux/filter.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/filter.h) — sock_filter, scratch and extension constants | `8b07bc3c8bcaa4b43318c43e588e36258bdc6a80848efce51158a274b664be7b` |
| [include/linux/filter.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/filter.h) — register mapping and bpf_anc_helper | `ab1bc5a09dfc3800d03bd2b47821574fd862ba79ae626b34d30d72bb86772b74` |
| [net/core/filter.c](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c) — packet helpers, convert_bpf_extensions, bpf_convert_filter, check_load_and_stores and bpf_check_classic | `c5104d63c5ffd45e12e9f18e9fe73787153a5bb4dd8d05674cbc3e6524f73f90` |
| [kernel/bpf/core.c](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/core.c) — interpreter shifts in SHT | `a0d603263bcc503050abbb2deac3a70079e244d2bd95ce92b984b1161f362cd3` |
