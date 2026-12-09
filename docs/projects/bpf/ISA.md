# Socket BPF and eBPF instruction codecs

Import `Silmaril.Machine.BPF.ISA.Defs` for executable definitions or
`Silmaril.Machine.BPF.ISA.Thms` for the laws. Names below are relative to
`Silmaril.Machine.BPF.ISA`. `Types` alone supplies both VM-facing instruction
types. These modules depend only on Lean core and each other.

## Wire format

`Wire.read` splits a list of octets into eight-byte slots and rejects a short
final slot. `Wire.write` flattens slots. Each dialect provides `Raw.pack` and
`Raw.unpack`. These are mutual inverses for **every** slot, including
unassigned opcodes, invalid registers and nonzero padding. Supply the target
ABI's endianness explicitly. The codec never consults the host.

| Dialect | Bytes 0–1 | Bytes 2–3 | Bytes 4–7 |
| --- | --- | --- | --- |
| `Classic` | unsigned 16-bit code | unsigned `jt`, then `jf` | unsigned `k` |
| `Extended` | opcode, then register pair | signed `off` | signed `imm` |

The low register nibble is `dst` on little-endian and `src` on big-endian.
A wide load occupies two slots. The first contains the low immediate and the
second the high immediate, even on big-endian targets. The first four bytes
of the continuation must be zero. All fields use `BitVec`. Read signed
displacements with `.toInt` and unsigned fields with `.toNat`. Constructing
a bit vector from a larger integer wraps modulo the field width.

## Typed syntax and limits

* `Classic.Insn` covers the 49 socket-filter opcodes in Linux
  `chk_code_allowed`, including A/X transfers, scratch memory, length and
  packet loads, MSH, ALU, branches and returns. `decodeLoose` uses the full
  16-bit opcode and discards unused fields. Strict `decode` requires those
  fields to be zero. Ancillary load offsets remain uninterpreted constants.
* `Extended.Core` covers arithmetic and conditional jumps at both widths,
  signed division/modulo, MOVSX, endian conversion, short and long jumps,
  local calls, exit, memory access, signed loads, RFC atomics, wide-load
  tags 0–6 and deprecated packet loads. MEMSX opcodes 0x81, 0x89 and 0x91
  follow RFC §5.2 and Linux `BPF_MEMSX`. The RFC's initial Appendix A table
  omits those three.
* `Extended.Insn H K` adds external calls with arbitrary helper and kfunc
  identifiers. In `Concrete`, call source 0 carries the helper immediate,
  source 1 a signed displacement in slots from the following instruction,
  and source 2 a `KfuncId` with a BTF identifier in `imm` and fd-array index
  in `off`. Zero index denotes vmlinux in Linux. Decoding preserves the
  immediate bits without resolving the identifier or checking its range.
* `Profile.rfc9669` requires zero offset for BTF calls (Table 18).
  `Profile.linux618` also accepts positive signed 16-bit indices for module
  kfunc calls. This is the only profile difference. Both use the canonical
  wide tags in Table 12, including zero high halves for tags 1, 3, 4 and 5.
  Linux-specific forms such as acquire/release atomics, address-space casts,
  pseudo conditional jumps and rewritten kernel instructions are outside
  this syntax.
* `Features` gates helpers, kfuncs, local calls, nonliteral wide references,
  legacy packet loads and atomics separately. These switches do not implement
  RFC conformance groups. `NoExternal` uses `Empty` for both call identifier
  types. `FeatureFree` additionally excludes every switchable core family.
  It still permits literal wide loads and ordinary memory operations.

Strict decoding checks canonical re-encoding, register numbers 0–10, MOVSX
widths and the selected profile and features. `Dispatch.candidate` alone
does **not** validate input. Encoders are total, including on structurally
invalid ASTs. There is no model here of R10 writability, scratch bounds,
immediate operand constraints, control-flow targets, relocation, execution,
program size or verifier acceptance. Empty streams round-trip. No kernel is
needed to run these checks.

## Laws and checks

In both dialects `fromBytes_iff` characterizes successful decoding by exact
byte equality with `toBytes`. For eBPF every instruction must also satisfy
`wellFormed p f`. `decode_iff` gives the corresponding instruction law.
`Extended.decodeProgram_iff` works directly on slot records.
`Extended.encode_length` relates record count to `Insn.slots`.

`Extended.encode_map` and `encodeProgram_map` commute identifier substitution
with encoding. The maps need not be injective. No inverse from a concrete ID
to a symbolic name is assumed. `Insn.disable_map`, `encodeWith_disabled` and
`decode_disabled` show that disabling features selects the same fragment
across substitutions and preserves the encoding of surviving instructions.

From the repository root with the pinned toolchain, run

```sh
lake build --wfail +Silmaril.Machine.BPF.ISA.Tests
```

`Tests` includes both byte orders, Linux fixture prefixes, the RFC register
example, external and local calls, signed arithmetic and loads, and malformed
slots and streams. The proofs establish properties of this codec. Agreement
with external specifications is supported by source review and test vectors.

## Pinned references

* [RFC 9669, §§3–5 and Appendix A](https://www.rfc-editor.org/rfc/rfc9669.html),
  October 2024. [Text](https://www.rfc-editor.org/rfc/rfc9669.txt) SHA-256
  `54f2d19798d73937befd63ebf7fa65f1a2f1d4a5be29404fb641ca73bb8a1469`.
* Linux v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.
  UAPI [filter.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/filter.h),
  [bpf_common.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf_common.h)
  and [bpf.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h).
* Linux [classic opcode list](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c#L990-L1054),
  [kfunc index interpretation](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/kernel/bpf/verifier.c#L3220-L3234),
  [socket-filter fixture](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/lib/test_bpf.c#L3617-L3620)
  and [wide-load fixture](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/lib/test_bpf.c#L4895-L4899).
