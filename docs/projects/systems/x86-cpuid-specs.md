# CPUID model sets, lawfulness, and partial information

This track adds `Silmaril.X86.CPUID.Specs` without changing the existing raw
CPUID or register APIs.

## Query and range model

`TypedQuery` retains the raw `UInt32` leaf and subleaf plus a `RangeClass`.
Classification distinguishes ordinary basic leaves (`< 0x40000000`),
hypervisor/vendor windows (`0x40000000`–`0x7fffffff`), extended leaves
(`0x80000000`–`0xbfffffff`), exceptional high-bit leaves
(`0xc0000000`–`0xc00000ff`), and unknown future values. `QueryPolicy` carries
separate basic and extended maxima and explicit subleaf policies. `decide`
returns an availability/unavailability reason and a witness for the successful
range branch. Unknown leaves are not normalized to zero; `Lawful.fallback_total`
only states totality.

## Sets and partial information

`ResultSpec` is a predicate on `(query, raw four-word result)`. `possible` is
existential projection to a query predicate; `cylinder` universally lifts a
query predicate to all words. `possible_cylinder_adjunction` proves the
expected implication adjunction. `SpecInter` and `BundleSpec.ofResultSpec`
provide leaf-level intersection and bundle-level pointwise satisfaction.

`restrictVisibility` models MSR- or mode-gated whole-leaf visibility by leaving
hidden queries unconstrained. `bitVisible` separately names a single advertised
bit, so individual feature gating is not conflated with whole-leaf visibility.
The examples include leaf-1 FPU, VME, APIC, SSE, SSE2, SSE3, and AVX eligibility,
which requires both an advertised leaf and the relevant bit.

## Configuration and CpuInfo

`QemuCpuConfig` models a QEMU `FeatureWord`-style configuration with named
leaf/register words, required and excluded masks, and possible model names.
`qemuHaswell` is a checked worked configuration with concrete leaf-1 ECX/EDX
feature words and model choices.

`CpuInfoShape` follows the public `cpuid` crate `CpuInfo` field names:
`vendor`, `brand`, `codename`, `num_cores`, `num_logical_cpus`,
`total_logical_cpus`, `l1_data_cache`, `l1_instruction_cache`, `l2_cache`, and
`l3_cache`. `compatible` treats an omitted expected cache as unconstrained;
`absent_l2_compatible` checks the requested “empty L2 is compatible” case.

## References and limits

* Intel SDM, Vol. 2A, `CPUID`: <https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html>
* QEMU x86 CPU feature configuration: <https://github.com/qemu/qemu/blob/master/target/i386/cpu.c>
* Rust `cpuid` crate `CpuInfo`: <https://docs.rs/cpuid/latest/cpuid/struct.CpuInfo.html>

The configuration model is a formal shape and checked example, not a complete
translation of every QEMU release or every CPUID leaf. MSR visibility is
represented as a predicate over queries; architecture-specific MSR semantics
remain outside this track. The `CpuInfo` decoder shape is faithful, while raw
brand/cache decoding from all leaves is intentionally left to a later decoder
track.
