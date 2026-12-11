# CPUID abstract data and assembly

Import [`Silmaril.X86.CPUID`](../../../Silmaril/X86/CPUID.lean) for the raw
oracle, indexed pages, exact register codecs, wire execution laws and bundle specifications.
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
| `VendorTriple`, `Pages.Payload12` | `Sets.vendor` | `vendorSelection` for EBX, EDX, ECX |
| `CPUIDWords`, `Leaf0`, `Leaf1`, `CPUIDResult l`, `Specs.TypedResult q` | `Sets.output` | `outputSelection` for EAX, EBX, ECX, EDX |
| `Pages.Data q`, `Pages.Leaf0Page`, `Pages.Leaf1Page` | `Sets.output` | Same four words |

The output tuple reuses `Ext.Wire.CpuidReply`. `outputCodec` accepts an
equivalence to `CPUIDWords`, allowing further lossless page interpretations
to inherit the same codecs. `vendor_projection` and `leaf_projection`
relate parsing a subset to parsing the larger selection. `Leaf0` retains
the maximum from EAX. The vendor bytes have no required character encoding.

See the [register guide](x86-registers.md) for the four sound and complete
capabilities, predicate refinement and carriers with additional state.
The [examples](../../../Silmaril/X86/CPUID/Examples.lean) exercise exact
observations, rejection cases and calling conventions.

## From an oracle to a typed page

[`CPUIDImplementation.page`](../../../Silmaril/X86/CPUID/Indexed/Defs.lean)
returns `Pages.Data q` at the exact input `q`. Construct an oracle from
a dependent reply function with `ofPages`. The two operations are inverses.
`Specs.TypedResult.pageEquiv` identifies the result of `Specs.observe`
with the same indexed page. `c.policyPage? p q` applies only the supplied
policy. `c.page? p q` uses `p.enumerated`, the same check as feature
coordinates. It adds discovery checks for leaves 7 and 0Dh. Other leaves
have only the policy's window and subleaf checks. See the
[enumeration rules](x86-cpuid-specs.md#checked-enumeration) for the required
probes, XSAVE bit and component masks.

`Pages.WordCodec.bijection` derives an exact output codec from any
`WordCodec`'s two inverse laws. The vendor codec uses the byte packing
inverses. `payload_projection` proves that the three-register parser agrees
with the vendor in the full leaf-0 page. See the [page and bitfield guide](x86-cpuid-pages.md)
for literal syntax, layout selection and pinned sources.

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

The [indexed execution laws](../../../Silmaril/X86/CPUID/Indexed/Thms.lean)
include `post_page` and `post_page_repr` for the exact retired selection.
`post_page?_some` characterizes when the checked read returns that page.
`project_page` and `lift_page` let a proof about page values use the same
sets of bundles as a proof about raw words. `post_page_project` applies
a bundle hypothesis directly to the selected registers.

```lean
module

public import Silmaril.X86.CPUID
public import Silmaril.X86.CPUID.Specs.Examples.Thms

open Silmaril.X86 Silmaril.X86.CPUID Silmaril.X86.CPUID.Specs.Examples
open Silmaril.Machine.ArchFragment (TotalParse)

example (s : State) (h : inputQuery s = ⟨1, 0⟩) :
    (TotalParse.parse (Registers.selected Sets.output_core (post (cpu true) s)) :
      Pages.Leaf1Page).edx.sse = true := by
  rw [post_leaf1 _ _ h]
  rfl
```

Here `cpu true` is a synthetic witness for selected QEMU Haswell-v2
constraints. The [integration tests](../../../Silmaril/X86/CPUID/Indexed/Tests.lean)
also check the ignored ECX input on leaf 0, a reserved bit retained by
the total codec and rejected by a refined parser, TSX clearing, and
an unavailable leaf with nonzero fallback. The
[enumeration tests](../../../Silmaril/X86/CPUID/Indexed/EnumerationTests.lean)
distinguish a missing SHA-512 observation from a clear flag and check
component discovery in both halves of the XSAVE masks.

## Targeted checks

```sh
lake build --wfail +Silmaril.Machine.ArchFragment.Codec \
  +Silmaril.Prelude.Bitfield.Examples +Silmaril.X86.Registers +Silmaril.X86.Registers.Tests \
  +Silmaril.X86.CPUID +Silmaril.X86.CPUID.Examples +Silmaril.X86.CPUID.Indexed.Tests \
  +Silmaril.X86.CPUID.Pages +Silmaril.X86.CPUID.Pages.Examples \
  +Silmaril.X86.CPUID.Specs +Silmaril.X86.CPUID.Specs.Tests
```
