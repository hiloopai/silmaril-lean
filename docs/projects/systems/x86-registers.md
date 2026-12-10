# x86 register observations and CPUID codecs

The public Lean entry point is `Silmaril.X86.CPUID.Registers`; CPUID-specific codecs are in
`Silmaril.X86.CPUID.Codec`, specifications in `Silmaril.X86.CPUID.Specs`, and the existing
byte-faithful machine bridge in `Silmaril.X86.CPUID.Wire`.

## Register sets

`RegisterSet` values are predicates `Register -> Bool`. The API includes named sets for:

- 64-, 32-, 16- and 8-bit general-purpose aliases;
- pointer, flags, segment, control and debug registers;
- XMM/YMM/ZMM, MMX and x87 state;
- CPUID input/output sets; and
- arbitrary subsets, unions, intersections and differences.

`Register.Value` is width-indexed. `RegisterFile` stores physical GPRs and ZMM cells, so
subregister and SIMD aliases are views of shared storage. `RegisterFile.write` models
zero-extension for 32-bit writes, partial low-byte/word writes, high-byte writes, and the
XMM/YMM alias rules. `RegisterFile.ofState` projects the existing x86 `State` into this richer
carrier while retaining extra architectural families as explicit zero-initialized fields.

## Generic codec laws

`Silmaril.Machine.ArchFragment.Codec` defines:

- `Registers` and `RegisterSubset` for exact selected observations;
- `CompleteFile` and `Implements`, allowing a carrier to implement every subset while carrying
  additional state;
- `SimplyRepresented`, written `Ty -|> Regs`;
- `PartialRepr`/`TotalRepr` and `PartialParse`/`TotalParse`, each with sound and complete laws;
- `Lossless` carrier equivalences and restriction/widening lemmas.

The CPUID codecs use exact record carriers for EAX/EBX/ECX/EDX, vendor triples, and EAX/ECX
input pairs. Total codec instances are provided for `CPUIDLeaf`, `CPUIDQuery`, `CPUIDWords`,
`VendorTriple`, `Leaf0`, `Leaf1`, and `CPUIDResult leaf`.

## Wire correspondence

`CPUIDImplementation.platform` is definitionally the existing `Ext.Wire.Platform` oracle.
`Silmaril.X86.CPUID.Wire` proves the four output writes, zero extension, and preservation of
RIP and flags for `Ext.Wire.cpuidState`. This keeps the abstract data independent of the
machine-state carrier while giving assembly proofs a direct register-state theorem.
