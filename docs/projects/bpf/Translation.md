# Classic socket BPF to eBPF

This compiler preserves the **socket verdict** of a checked classic program.
A return supplies its unsigned 32-bit value. Packet failure and division or
remainder by zero both supply zero. The target exits with the zero-extended
verdict. The observation does not distinguish a drop from an explicit return
of zero or model what the socket does with the result.

## Entry points

Import [Defs](../../../Silmaril/Machine/BPF/Translation/Defs.lean) for execution
and [Thms](../../../Silmaril/Machine/BPF/Translation/Thms.lean) for proofs.
Names below belong to `Silmaril.Machine.BPF.Translation`.

| API | Contract |
| --- | --- |
| `compile p` | Check a list of classic instructions, then emit core instructions. Use `Option (List ISA.Extended.NoExternal)` or instantiate either identifier type freely. |
| `compileRaw rs` | Strictly decode classic records and emit extended records. |
| `compileBytes src dst bs` | Strictly decode and compile eight-byte slots. Source and destination byte orders are independent. |
| `flat packet`, `entry e w` | Construct a classic environment and initialize the extended VM with the same bytes and a fresh stack. |
| `features p`, `budget p.length` | Decoder switches and sufficient target fuel. |

Failure returns `none`. The byte compiler rejects partial slots, unknown
opcodes and noncanonical unused fields, even if the loose classic decoder
would ignore the latter. `accepts` requires `Classic.verify p.toArray` and
`p.all supported`. The verifier checks length (1–4096), operands, forward
control flow, termination and scratch initialization requirements. The
translation rejects ancillary selectors and negative ABS and MSH offsets.
These restrictions apply even to unreachable instructions.

## Packet and register convention

The initial R1 holds the low 32 bits of packet length. The prologue saves
length in R9 and initializes R0 (A) and R7 (X) to zero. The VM supplies packet
bytes through its world. This is a model calling convention. Linux's native
conversion uses a socket context pointer and can generate helper calls.

IND adds X and the immediate modulo 2³², then interprets the result as
signed. The classic VM can resolve negative offsets relative to network or
MAC headers. The extended VM drops such packets. For a program containing
IND, `PacketProfile p e` therefore requires `e.networkOffset ≥ e.packet.size`
and `e.macOffset = none`. This places every network-relative read beyond the
packet. `flat packet` meets the requirement for every packet. Without IND,
the proof permits arbitrary header metadata.

## Lowering and proof

- Byte, halfword and word packet loads read in network order. MSH saves A
  in R8 while computing X from the low nibble. R7–R9 survive legacy loads.
- All 16 scratch words occupy aligned four-byte spans at R10 − 4(k + 1).
  The invariant relates their bytes to classic words in either host order.
- ALU32 and unsigned JMP32 preserve the classic width, including high-bit
  immediates. DIV X and MOD X branch around an early zero return when X is
  nonzero. The source checker rejects constant zero divisors.
- Each source instruction emits one to six single-slot instructions. A
  conditional jump skips the false-arm JA on the true path. `label_step` and
  `offset_exact` account for variable block sizes and signed 16-bit offsets.
  Source length bounds the displacement by 6 × 4096 + 1.

`compile_correct` proves both VMs halt with matching verdicts for every
accepted program, admissible packet, target configuration, shared state and
driver, with target fuel ≥ 3 + 6 × source length. The proof simulates actual
fetched transitions and uses the classic verifier's termination theorem.
`emit_correct` also applies to unchecked halting runs under the stated size
and packet restrictions. `emit` and `lower` alone do not validate programs.

`compile_map` proves invariance under substitution of helper and kfunc
identifiers. `emit_wellFormed` proves structural representability, with every
optional family disabled except legacy packet access when used. Both
`compileRaw_commutes` and `compileBytes_commutes` prove equality with the
typed compiler after decoding, including rejection. `compileBytes_correct`
links successful translations to both strict decodings. `runBytes_correct`
additionally uses `Classic.checkBytes` and `Extended.runBytes` with output
byte order equal to the VM host order.

The bytecode results hold for the ISA's Linux and RFC profiles. Packet access
uses the deprecated optional RFC packet group. No kernel acceptance, JIT
behavior, equality with Linux's emitted code, execution cost, or equality of
final machine states is claimed.

## Checking

```sh
lake build --wfail +Silmaril.Machine.BPF.Translation.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.Translation.Tests
```

[Tests](../../../Silmaril/Machine/BPF/Translation/Tests.lean) includes independent
cross-endian byte strings, both VM verdicts, malformed input, relocation over
long blocks, wrapped IND, short packets, both stack byte orders and zero
divisors. All vectors use kernel reduction.

## Public references

- Linux v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.
  [Socket records and selectors](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/filter.h),
  [classic opcodes and limit](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf_common.h),
  [extended slots](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h),
  [conversion and classic checks](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c#L567-L1153).
- [RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html), §§3–5, including
  [legacy packet access](https://www.rfc-editor.org/rfc/rfc9669.html#section-5.5).
