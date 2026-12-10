# x86 CPUID abstract data

This contribution introduces `Silmaril.X86.CPUID`, a first abstract-data API
for register observations.  It is intentionally a **lossless raw layer**:
unknown leaves, ECX subleaves, reserved bits, and future values remain values
rather than being rejected or silently normalized.

## Register sets and representations

`CPUID.Register` names full general-purpose registers, 32-bit views, pointer
names, and segment names. `CPUID.RegisterSet` names reusable subsets including
`gpr64`, `gpr32`, `pointers`, `segments`, `general`, `all`, and the CPUID output
sets. `CPUID.RegisterFile` is a total carrier and may contain additional state.
`SimplyRepresented α S` supplies a representation, a parser, and the
round-trip/injectivity laws. `PartialRepresentation` adds the converse law;
`TotalRepresentation` states parser totality. The notation `α -|> S` names the
relation without conflating it with a machine's legality predicate.

The first slice represents CPUID leaf 0's vendor triple in EBX/EDX/ECX order
and leaf 1's four raw words in EAX/EBX/ECX/EDX order. The leaf-0 maximum is not
part of the vendor triple: callers must retain it separately in `CPUIDWords`.
The existing `Ext.Wire.CpuidReply` is connected by proved `toReply`/`ofReply`
round trips.

## Interpretation and architecture connection

`Leaf1` exposes named interpretations for stepping, model, family, FPU, VME,
APIC, SSE, SSE2, SSE3, and AVX bits while retaining all four source words.
This distinction matters: a feature bit can be gated independently from the
availability of a whole leaf, and neither operation should erase opaque data.
`CPUIDImplementation` is a total raw oracle over `CPUIDLeaf`; `CPUIDLawful` is
an additional predicate, not baked into the representation. Its `platform`
method feeds the existing `Ext.Wire` CPUID execution model, whose state bridge
reads EAX/ECX and writes zero-extended EAX/EBX/ECX/EDX.

The existing x86 architecture fragment already treats overlapping views such
as EAX/AX/AL as views of a full storage cell rather than independent cells.
This API follows that invariant and is suitable for later integration with
calling conventions and typed register footprints.

## Scope and limits

This is the first bounded slice, not a claim to cover every CPUID leaf or every
register class semantically. Segment/control/debug/vector registers are named
where useful but their architectural descriptor state is not modeled here.
Leaf 2+ interpretation, MSR-gated leaf restrictions, QEMU configuration
spaces, monotone feature-specification classes, and a macro-generated complete
bitset vocabulary remain follow-up work. No hardware correspondence theorem is
claimed.

## References

* Intel 64 and IA-32 Architectures Software Developer's Manual, Vol. 2A,
  `CPUID` instruction: <https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html>
* OSDev x86-64 register overview (register naming reference):
  <https://wiki.osdev.org/CPU_Registers_x86-64>
* Existing executable model: `Silmaril/X86/Ext/Wire/Semantics.lean` and
  `Silmaril/X86/Features/Cpuid/Extension.lean`.
