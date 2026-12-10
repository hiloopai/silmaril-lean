# CPUID abstract data and assembly

Import [`Silmaril.X86.CPUID`](../../../Silmaril/X86/CPUID.lean) for the raw
oracle, exact register codecs, wire execution laws and bundle specifications.
A `CPUIDQuery` retains both input words. `CPUIDImplementation.result`
returns four raw words for every query, even an unavailable one.

## Which registers represent a value?

The [codec instances](../../../Silmaril/X86/CPUID/Codec/Defs.lean) connect
each value to `Silmaril.X86.Registers S`. The selection equivalences work
in both directions for every bit pattern.

| Value | Selection | Ordered tuple |
| --- | --- | --- |
| `CPUIDLeaf` | `Sets.leaf` | `eaxSelection` for EAX |
| `CPUIDQuery`, `Specs.TypedQuery` | `Sets.input` | `inputSelection` for EAX, ECX |
| `VendorTriple` | `Sets.vendor` | `vendorSelection` for EBX, EDX, ECX |
| `CPUIDWords`, `Leaf0`, `Leaf1`, `CPUIDResult l`, `Specs.TypedResult q` | `Sets.output` | `outputSelection` for EAX, EBX, ECX, EDX |

The output tuple reuses `Ext.Wire.CpuidReply`. `outputCodec` accepts an
equivalence to `CPUIDWords`, allowing further lossless page interpretations
to inherit the same codecs. `vendor_projection` and `leaf_projection`
relate parsing a subset to parsing the larger selection. `Leaf0` retains
the maximum from EAX. The vendor bytes have no required character encoding.

See the [register guide](x86-registers.md) for the four sound and complete
capabilities, predicate refinement and carriers with additional state.
The [examples](../../../Silmaril/X86/CPUID/Examples.lean) exercise exact
observations, rejection cases and calling conventions.

## What does executing CPUID establish?

[`Wire.Thms`](../../../Silmaril/X86/CPUID/Wire/Thms.lean) checks the
unprefixed bytes `0F A2` and their execution in the local x86 model.
`inputQuery` parses EAX and ECX **before** the writes. `post_output`
proves that parsing the retired output equals the oracle answer.
`post_representation` identifies the entire selected poststate with the
encoding of that answer.

All four GPRs contain zero-extended 32-bit results. Every alias of every
other GPR is unchanged. Flags, FS.base and memory are preserved.
The register effect alone leaves RIP alone. Retirement advances RIP by
two bytes. `sysv_saved_iff` shows exactly when the instruction preserves
the System V callee-saved registers. The new RBX must equal the old RBX.
A wrapper can save and restore RBX when this is not guaranteed.

The optional [`CPUID.Fragment.Thms`](../../../Silmaril/X86/CPUID/Fragment/Thms.lean)
connects this poststate to the existing processor profile and architecture
fragment. Given the same platform, a fetch beginning with these bytes and
execute permission for both, `step_cpuid` proves retirement with the
changed core and the same extended storage and memory.

## How do specifications apply?

The input determines the index of the result. Raw output words alone cannot
identify which query produced them. [`post_typed` and `post_project`](../../../Silmaril/X86/CPUID/Thms.lean)
connect actual execution to query-indexed results and projections of bundle
predicates. Codecs preserve arbitrary bits. Availability, lawfulness,
MSR effects, selected QEMU profiles and CpuInfo extraction are described
in the [Specs guide](x86-cpuid-specs.md). These are proofs about the local
model and its stated assumptions. Hardware correspondence is outside scope.

```sh
lake build --wfail +Silmaril.X86.CPUID +Silmaril.X86.CPUID.Examples +Silmaril.X86.CPUID.Specs.Tests
```
