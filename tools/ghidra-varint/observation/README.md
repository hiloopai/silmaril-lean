# SQLite scratch-byte observations

At offset 59 of the public-domain [SQLite 3.50.4 codec fixture](../codec/README.md),
the Ghidra p-code loads a byte, clears bit 7, stores the result and loads
it three more times to compute flags. The [raw image](../../../Silmaril/Machine/Ghidra/Varint/Codec/Fixture.lean)
and its interpreter retain all five events. The comparison packet computes
the flags from the saved result. It has one load and one store.

For plain sequential RAM, Lean proves equality of the two executions under
the observation below, including first faults. With the original event
observation they differ whenever this packet completes. **Neither result
establishes ISA soundness.** The formal comparison is between two p-code
images and also applies to the [shared Lean graph](../../../Silmaril/Machine/Ghidra/Backends/Codec/Thms.lean).

## Replay

From the repository root, with the [pinned Lean toolchain](../../../lean-toolchain)
available through elan, Bash, Python 3 and sha256sum, run

```sh
tools/ghidra-varint/observation/check.sh
```

The standalone Lake project has no external packages. It verifies the
[fixture digests](../codec/SHA256SUMS) and byte slice, builds with warnings
as errors, runs [controls and a transitive axiom audit](../../../Silmaril/Machine/Ghidra/Backends/Codec/Observation/Checks.lean)
and replays the theorem header and imports with `leanchecker --fresh`.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The
root project also supports

```sh
lake build --wfail +Silmaril.Machine.Ghidra.Backends.Codec.Observation.Checks
```

## Contract

See the [definitions](../../../Silmaril/Machine/Ghidra/Backends/Codec/Observation/Defs.lean),
[theorem statements](../../../Silmaril/Machine/Ghidra/Backends/Codec/Observation/Thms.lean)
and [proofs](../../../Silmaril/Proofs/Machine/Ghidra/Backends/Codec/Observation/).

| Scope | Kernel-checked result |
| --- | --- |
| One packet | `mask_outcomes` computes both outcomes for arbitrary PC, layout, registers and caller state. `pc59_outcome` specializes to the actual source step. `mask_step` equates the outcomes after projection. `raw_ne_saved` proves original inequality exactly on success. |
| Address and memory | `stack_invariant`, `address_eq` and `scratch_region` locate the byte at scratch[0] in guarded calls. `store_read` proves a subsequent load returns the stored low byte under **any** log, with no further fault. |
| Packet reuse | `replace_iff` requires exact bytes, size and operations. `replace_step` proves the local projection for every accepted packet at any marker. The whole-image theorem uses only offset 59. |
| Put, helper and get | `projected_eq` and `graph_projected` give equality of the full projected run and the saved-packet run for every input and fuel. `projected_invoke` connects the result to `invoke`. `same_frames` and `fault_iff` give identical PCs, post-registers, data images and first faults. |
| Original observable | `raw_trace_iff` gives exact raw trace equality iff no mask completed, even for faults and exhaustion. On return, `event_gap` gives a common caller prefix and a length difference of three per completed mask. `get_intact` gives full unprojected run equality for get. Both edges of every conditional in its range stay at or above 272. |

The raw packet first checks the load's bounds, then initialization. Either
fault is identical in both packets. Otherwise, for the byte `b` at
`a = (RSP − 10) mod 2^64`, let `v = b AND 127`. Both advance five bytes,
write `v` at `a`, clear CF, OF and SF, set ZF for zero and PF for even
parity, and preserve the other modeled registers and bytes. Unique-space
temporaries are local to the marker. The store preserves the backing
array's base and size and initializes the cell. Region checks use the
same intervals for reads and writes. Loads change only the log, so
`store_read` applies repeatedly. These facts follow from the
[RAM definitions](../../../Silmaril/Machine/Ghidra/Varint/Codec/Memory.lean).
The packet proof requires no premise of successful execution.

`projected` starts from the caller's entire log. For each completed marker
it extracts only the newly appended slice. At 59 it retains events 0 and
1 of the five, omitting events 2–4 (zero-based p-code operations 6, 8,
10). Everywhere else it appends the whole slice. The proof uses the fact
that changing the log cannot affect the choice of successor, fault, data
or fresh events. It proceeds by induction on marker fuel, including return.
A faulting marker contributes no post-state in this interpreter. The
completed prefix remains visible. An invalid layout faults before the
fuel check. There is no termination or fuel-monotonicity claim.

Use `projected` on the pinned image. The lower-level slice helper
`projectFrom` does **not** authenticate untrusted traces. The production
decoder rejects `savedCode` as a profile mismatch. The separate
[`projectPut?` comparison](../../../Silmaril/Machine/Ghidra/Varint/Codec/Trials.lean)
requires equality with an independently predicted entire put result.
The tests compare both projections on short, boundary and full-width
calls. The proof here needs no prediction of the wire format or save count
and makes no universal claim about `projectPut?`.

Controls cover all 256 input bytes, an identical five-event caller prefix,
a later identical copy read, a five-event slice at another marker, malformed
bytes and operations, missing initialization, partial backing, invalid layout,
exhaustion on both sides of 59 and a later bounds fault. Changing the
stored byte before the next load gives a different flag result.

## Independent Sail x86 boundary

The reference is [sail-x86-from-acl2 at 0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf][pin].
This revision fixes the decoder, operand path and undefined-flag policy
used to choose the comparison. In unprefixed 64-bit mode,
`80 64 24 f6 7f` is `AND byte ptr [RSP-10], 0x7f`. ModR/M selects
`/4`, the SIB selects RSP with no index, and the signed displacement is
−10. [Dispatch][step] selects operation 3. The [immediate handler][handler]
reads the operand, reads the immediate from the instruction stream,
checks length, computes the result and flags, writes the operand, then
writes flags and advances the instruction pointer. [Byte dispatch][spec]
and [AND][and] derive CF, OF, SF, ZF and [PF][pf] from the operation
without three further data reads. AF is marked undefined.
[Flag writeback][flags] calls `undef_flg` for AF, ultimately using
[Sail undefined][undef]. No particular AF value is justified.

The [application memory primitives][ram] use signed 48-bit canonical
addresses and zero-extend the 48-bit address when indexing memory.
The [prelude][trap] throws messages for faults and model errors. An
oracle harness must specify address embedding and memory routing and
account for those exceptional paths. The Lean array guard by itself
implements neither the Sail address convention nor its exception model.

The source inspection motivates the observable. No Sail interpreter,
emitted program, external backend or oracle result is part of the proof.
The byte-slice check and exact-lift guard do not verify fetch or decoding.
An ISA theorem would need independent Sail x86 execution from the same
fixed bytes and an explicit state and behavior relation. Its obligations
include the following.

* Harvard separation makes the instruction image immutable and disjoint
  from mutable data. Instruction fetches, including displacement and
  immediate reads, must use that image at the agreed base and PC.
* Data accesses must be private sequential RAM with stable mapping,
  permissions and values between store and re-reads. Exclude MMIO,
  volatile effects, concurrent writers, interrupts that change memory,
  watchpoints and observers of read count or timing.
* Match 64-bit mode, address and operand sizes, segment bases, canonical
  addresses, instruction length, stack and initial registers. The codec
  layout guard reserves disjoint 9-byte buffer, 8-byte result and 18-byte
  scratch/linkage ranges within 64 bits. It permits partial backing.
  Valid layout alone does not guarantee initialized, accessible x86 memory.
* Relate or exclude faults from fetch, address translation, permissions,
  alignment and traps. Codec bounds and initialization errors are abstract
  diagnostics. Packet-internal effects on a trap are outside this trace.
  The [return abstraction](../../../Silmaril/Machine/Ghidra/Varint/Codec/Run.lean)
  assumes valid caller linkage and omits its address load and stack update.
* Match the modeled flags and other live state. AF and unmodeled flag bits
  must be irrelevant to subsequent behavior or related for every permitted
  oracle choice. Trust in the pinned ISA model, its configuration and
  interpretation of undefined values would need to be explicit.

Harvard separation alone supplies none of the RAM, linkage, flag or trap
conditions above. Behavior-set inclusion, input-domain monotonicity and
agreement with independently fetched x86 execution remain separate obligations.

[pin]: https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model
[step]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/step.sail#L1108-L1133
[handler]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/arith_and_logic.sail#L123-L149
[spec]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/arith_and_logic_spec.sail#L10-L18
[and]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/and_spec.sail#L4-L13
[pf]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/rflags_spec.sail#L100-L102
[flags]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/register_readers_and_writers.sail#L522-L619
[undef]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L82
[ram]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/application_level_memory.sail#L8-L30
[trap]: https://github.com/rems-project/sail-x86-from-acl2/blob/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model/prelude.sail#L66-L70
