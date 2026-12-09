# Safety of Extended BPF programs and bytecode

[Safety.Defs](../../../Silmaril/Machine/BPF/Safety/Defs.lean) instantiates the
[Verifier](Verifier.md) certificate checker directly on the [Extended VM](Extended.md).
[Safety.Thms](../../../Silmaril/Machine/BPF/Safety/Thms.lean) gives the guarantees below.
Names are in `Silmaril.Machine.BPF.Safety`.

| Interface | Guarantee on acceptance |
| --- | --- |
| `check fuel p` | `check_sound` proves `FaultFree p`. |
| `Verifier.checkCert entry (transfer p) cert` | `certificate_sound` gives the same result for an independently produced certificate. |
| `checkBytes order profile features fuel bs` | `checkBytes_sound` recovers a well-formed, fault-free program that encodes to exactly `bs`. |
| `checkRanked fuel rank p` and `checkRankedBytes order profile features fuel rank bs` | In addition to fault freedom, `checkRanked_exits` and `checkRankedBytes_exits` prove that the executable VM reaches an exit with some finite budget. |

## Quantifiers and assumptions

`FaultFree p` excludes every `Extended.Fault`, including UB and VM rejection, for
every bounded relational `Run`. It quantifies over the shared state type, configuration,
environment relation, world, context address, execution budget and final state.
`run_noFault` covers every executable driver. Entry is exactly `Extended.initial world ctx`,
which installs frame zero and initializes R1 and R10. Arbitrary mid-execution states
and other entry conventions are outside the theorem.

For bytes, use the same [ISA](ISA.md) profile, feature flags and byte order as the VM.
`RunBytes_noFault` and `runBytes_noFault` use `cfg.host` as the decoder order.
Malformed records and disabled features anywhere in the stream reject before analysis.
The decoded checker inspects reachable instructions and makes no global syntax claim.

The worklist budget limits certificate discovery. Acceptance requires the entry and
every successor in the final certificate, with successful transfer at every member.
`models` proves the local simulation against `Extended.Step`. Safety permits cycles.
The ranked checker also requires a strict decrease on every edge. It cannot certify a
cycle through identical abstract states, even if a concrete counter guarantees exit.

## Coverage and limits

* Register initialization, R10 write protection, 32/64-bit ALU, negation, sign
  extension, swaps, wide literals, conditional and unconditional jumps and exit.
  The VM's slot fetch rejects jumps into wide continuations. Both conditional
  successors must be covered regardless of operand values.
* Ordinary stack loads, signed loads and stores through R10. The checker verifies
  the full effective span in frame zero, requires natural alignment for every
  configuration and tracks initialized addresses byte by byte. Mixed-width and
  overlapping stores can establish that a later read is initialized.
* Legacy absolute and indirect packet reads use the VM's packet profile. A failed
  read exits with zero. A successful read initializes R0 and clears R1–R5.
* Reachable external and local calls, relocations, atomics and other memory bases
  reject. No constraints on external replies, incoming byte permissions, packet
  length or context address are needed. There is no pointer provenance or scalar
  range analysis. A word in an initialized register can be copied or returned
  regardless of its origin.

The result concerns this VM's fault semantics. It establishes neither Linux verifier
acceptance nor kernel or JIT behavior. It makes no completeness or performance claim.

## References and checks

The wire and instruction conventions come from [RFC 9669 §§3–5](https://www.rfc-editor.org/rfc/rfc9669.html#section-3)
and the Linux v6.18 [UAPI](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h).
The [Linux frame constants](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/linux/filter.h)
and [verifier overview](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/Documentation/bpf/verifier.rst)
motivate the stack profile. The linked VM, ISA and Verifier contracts state the
model-specific choices and source pins.

The [test vectors](../../../Silmaril/Machine/BPF/Safety/Tests.lean) cover both wire
orders, packet results, a rejected read that faults in the VM, stack boundaries,
wide slots, a conditional back edge and a self-loop proved to exhaust every execution
budget. Run the following with the repository toolchain.

```sh
lake --wfail build +Silmaril.Machine.BPF.Safety.Thms +Silmaril.Machine.BPF.Safety.Tests
lake env leanchecker --fresh Silmaril.Machine.BPF.Safety.Tests
```
