# Platform-assisted classic BPF translation

For **every filter accepted by `Classic.verify` and every `Classic.Env`**,
the symbolic eBPF program exits with the zero-extended classic socket
verdict. A runtime drop has verdict zero. The result also holds after
relocation if the selected external operation satisfies `HostContract`.

This is a model ABI. It assigns no Linux helper number and makes no claim
about helper availability, kernel acceptance, native conversion or JITs.
The [core-only compiler](Translation.md) remains available for its smaller
packet profile and needs no external contract.

## Entry points

Import [Defs](../../../Silmaril/Machine/BPF/PlatformTranslation/Defs.lean)
or [Thms](../../../Silmaril/Machine/BPF/PlatformTranslation/Thms.lean).
The namespace is `Silmaril.Machine.BPF.PlatformTranslation`.

- `compile p` checks `Classic.verify p.toArray`. The symbolic instructions
  have helper type `Unit` and kfunc type `Empty`. `emit p` omits validation.
- `host e` interprets the symbolic program. `bindReader reader q` substitutes
  one caller-selected identifier. `install reader e fallback` supplies the
  specified interpretation at that identifier and delegates other calls.
- `compileBytes src dst reader bs` uses `Classic.checkBytes`, including its
  loose treatment of unused fields, then emits strict target records.
  The input and output byte orders are independent. `reader` is an opaque
  32-bit relocation value. Only the helper family is enabled by `features`.
- Use `Translation.entry e w` and at least `budget p.length` target steps.
  R1 initially supplies the low 32 bits of the packet length. The prologue
  saves length in R9 and zeroes A (R0) and X (R7).

## Read contract

The [host model](../../../Silmaril/Machine/BPF/PlatformTranslation/Host.lean)
receives a single read request and knows the classic environment. It has
no filter to execute. All six tags are local ABI argument values.

| R2 | Read | Other inputs |
| --- | --- | --- |
| 0, 1, 2 | Packet byte, halfword, word | R1 carries the effective offset |
| 3, 4, 5 | Classic absolute byte, halfword, word | R1 carries the offset or selector, R3 and R4 carry A and X, R5 carries the source instruction index |

Packet mode uses `Classic.packetLoad`, including signed network- and
MAC-relative offsets, headroom, bounds and network byte order. Absolute
mode uses `Classic.absLoad`, including all 16 ancillary selectors. CPU and
random observations use the original instruction index. Netlink attributes
and the XOR selector can depend on A and X. The proof shows that absolute
reads never depend on classic scratch memory.

A successful reply returns a zero-extended word in R0. The VM invalidates
R1–R5. Failed reads use the VM's terminating reply with the specified
verdict, including the incoming A when IFINDEX or HATYPE lacks a device.
Both replies leave the world unchanged. Malformed requests fail. This
terminating reply and the environment's metadata and observation functions
are explicit modeling assumptions.

IND computes its wrapped 32-bit offset in eBPF. MSH saves A in R8, requests
a packet byte, masks and shifts it into X, then restores A. Neither
instruction dispatches ancillary selectors. All other instructions reuse
the core compiler's lowering and its public block simulation. The target
runs the branches, ALU, scratch accesses, zero-divisor guards and returns.
The helper cannot select a successor instruction.

## Results and limits

- `compile_iff` identifies the acceptance domain exactly. `verify_correct`
  proves termination and verdict correspondence with the symbolic driver.
  `compile_correct` permits any driver satisfying the read contract, any
  shared state and either host byte order.
- `label_step` and `offset` justify relocation. Each block uses at most eight
  single-slot instructions. At most 4095 instructions follow a jump, so
  even 8 × 4095 + 1 fits the signed displacement. Sufficient fuel is
  3 + 8 × source length.
- `bindReader_map` commutes with identifier substitution. `run_bindReader`
  preserves the entire **target** run at every fuel under the contract.
  `install_contract` gives an executable witness.
- `emit_wellFormed` and `compileBytes_commutes` establish structural
  representability and the typed/bytecode diagram for both ISA profiles.
  `runBytes_correct` covers arbitrary successful byte translations, including
  loose input, with target byte order equal to the VM host order.
- `agrees_with_core` proves the two compilers give the same verdict on
  the domain of the core-only theorem. Equality of classic and extended
  final states, costs, drop reasons and external traces is outside the
  observation.

## Checking

```sh
lake build --wfail +Silmaril.Machine.BPF.Translation.Tests +Silmaril.Machine.BPF.PlatformTranslation.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.PlatformTranslation.Tests
```

[Fixtures](../../../Silmaril/Machine/BPF/PlatformTranslation/Tests.lean)
cover all selectors, missing devices, header-relative and wrapped loads,
original instruction indices across jumps and calls, scratch preservation,
cross-endian bytes, rejection and a missing host binding. The literal
relocation pattern in the wire fixture has no Linux meaning.

## Public references

- Linux v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.
  [UAPI selectors and offsets](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/filter.h),
  [packet access and conversion](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/net/core/filter.c),
  [extended record layout](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h).
- [RFC 9669 §§3–4](https://www.rfc-editor.org/rfc/rfc9669.html#section-3)
  for instruction encoding, ALU, jump and call syntax.
