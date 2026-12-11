# CPUID observations and partial specifications

Import [`Silmaril.X86.CPUID.Specs`](../../../Silmaril/X86/CPUID/Specs.lean)
for the public API. A bundle is the total function `CPUIDImplementation.result`
at a fixed processor state. `BundleSpec.models` applies a predicate to that
function. For example, the following combines a CPU profile with a partial
description of the observed caches.

```lean
module

public import Silmaril.X86.CPUID.Specs.Examples.Thms

open Silmaril.X86.CPUID.Specs
open Silmaril.X86.CPUID.Specs.Examples

example :
    ((haswellV2.satisfies policy).inter
      (CpuInfo.compatible { info with l2_cache := none } extraction)).models (cpu true) :=
  ⟨v2_admitted, l2_wildcard.1⟩
```

The [synthetic tables](../../../Silmaril/X86/CPUID/Specs/Examples/Defs.lean)
satisfy selected constraints. They are independent of any processor dump.
Build the library and the separate regression root, which includes the
[witness proofs](../../../Silmaril/X86/CPUID/Specs/Examples/Thms.lean), with

```sh
lake build --wfail +Silmaril.X86.CPUID.Specs +Silmaril.X86.CPUID.Specs.Tests
```

## Which queries are supported?

[`observe` and `implement`](../../../Silmaril/X86/CPUID/Specs/Range/Defs.lean)
are inverse conversions between implementations and functions returning a
`TypedResult q` indexed by **both** input words. `TypedQuery.kind` is computed
from the input leaf. `TypedResult.toLeaf` forgets the subleaf index and retains
all four words in the existing `CPUIDResult`.

These window boundaries are model conventions. `highBit_eq_testBit` relates
the split at `0x80000000` to EAX bit 31.

| Input EAX (inclusive) | Range test |
| --- | --- |
| `00000000..3fffffff` | At most the basic maximum from `0.0:EAX`, itself in this window |
| `40000000..400000ff` | Hypervisor window, explicit `custom` predicate |
| `40000100..7fffffff` | Other low custom leaves, explicit predicate |
| `80000000..bfffffff` | At most the extended maximum from `80000000.0:EAX`, itself in this window |
| `c0000000..ffffffff` | High custom leaves, explicit predicate |

Here `leaf.subleaf:output` uses hexadecimal input words. Custom leaves default
to unavailable. An extended probe returning a value outside the extended
window yields `none`. A value inside the window is treated as an advertisement.
If an unavailable probe could mimic one, set `probeExtended := false` using
external knowledge. `basic_independent` and `extended_independent` establish
that changing the other maximum leaves each window's range test unchanged.

`supports` also checks the per-leaf policy. `absent` allows holes,
`upTo n` includes indices 0 through n, `sparse xs` admits only listed indices,
and `ignored` admits every input ECX. `Lawful` requires ignored inputs to
produce the same words as index zero, including at the advertised roots.
It checks the declared maxima against `reported` and enforces a separately
chosen fallback at each rejected input (unspecified, zero, or an alias).
`read?` and `observe?` return `none` for such inputs regardless of the raw
value. `complete_lawful` constructs a lawful zero-fallback implementation
from a table with consistent root observations and policies.

These laws describe the selected enumeration and fallback contract. They do
not validate every architectural leaf. Additional constraints can be
intersected with `Lawful p m fallback` as bundle predicates.

### Checked enumeration

[`QueryPolicy.enumerated`](../../../Silmaril/X86/CPUID/Specs/Enumeration/Defs.lean)
combines `supports` with `enumerationGuard`. The following rules use
[Intel SDM Vol. 1, 253665-093US, tables 21-17–18](https://cdrdv2-public.intel.com/929351/253665-093-sdm-vol-1.pdf#page=464)
and [tables 21-34–36](https://cdrdv2-public.intel.com/929351/253665-093-sdm-vol-1.pdf#page=480).
The processor's basic maximum must reach the requested basic leaf.
The policy must admit the query and each required probe.

| Leaf | Additional checks |
| --- | --- |
| 7 | Require 0.0 and 7.0. The index must be at most the full unsigned 7.0:EAX. |
| 0Dh | Require 0.0, 1.0 and XSAVE (1.0:ECX bit 26). Indices 0 and 1 are discovery records. For a component, require both records and a set bit at the index in either 0D.0 EDX:EAX or 0D.1 EDX:ECX. |
| All others | Only the caller's policy and the reported window checks apply. |

The component range is **2 through 62 decimal**, following the
[SDM enumeration loop](https://cdrdv2-public.intel.com/929351/253665-093-sdm-vol-1.pdf#page=482).
Indices 63 and above are rejected. Requiring both discovery records
for components is a conservative choice when the caller masks one.
The masks report supported bits of XCR0 and IA32_XSS. Live register
settings, OSXSAVE, current accessibility of individual states and
reserved-bit legality are outside this check. The synthetic high-half
tests exercise the 64-bit encoding even where current tables reserve bits.
These rules do not depend on which manual profile interprets the reply.

| Observation | Raw | Policy only | Checked enumeration |
| --- | --- | --- | --- |
| Words | `c.result q` | `p.read? c.result q` | `p.checkedRead? c.result q` |
| Typed result | `observe c t` | `p.observe? c t` | `p.checkedObserve? c t` |
| Indexed page | `c.page q` | `c.policyPage? p q` | `c.page? p q` |

`Coordinate.supported` uses `enumerated`. `page?_supported` proves
agreement for every coordinate. `possibleBit_checked` requires a
successful checked page from a witness in the bundle set.
[`EnumerationConsistent p`](../../../Silmaril/X86/CPUID/Specs/Enumeration/Thms.lean)
is an optional bundle predicate equivalent to agreement between
`supports` and `enumerated` at every query. Under this assumption
checked and policy-only reads agree, and `Lawful` fallback applies
to every rejected checked read. Policy holes remain legal.

The [regressions](../../../Silmaril/X86/CPUID/Indexed/EnumerationTests.lean)
show why `Lawful` alone is insufficient. A policy admits 7.1 even
though 7.0 reports maximum zero. The checked SHA-512 observation is
`none` for both set and clear raw bits. Raising the maximum to one
allows `some true` and `some false` respectively. Intel specifies zero
words for out-of-bounds leaf-7 subleaves. The nonzero test reply
deliberately violates that rule. The guard rejects it without rewriting
the raw oracle or imposing a fallback on other bundles.

## Reasoning about sets

[`project B q w`](../../../Silmaril/X86/CPUID/Specs/Sets/Defs.lean)
means some bundle in B returns w at q. `lift R c` requires R at every query.
The [adjunction](../../../Silmaril/X86/CPUID/Specs/Sets/Thms.lean) is

`project B ⊆ R ↔ B ⊆ lift R`.

Here inclusion is `implies`. Both maps are monotone. Lifting preserves
intersection. Projecting an intersection yields a subset of the intersection
of projections. The Haswell witnesses explain why equality can fail. Both
profiles admit the same leaf-0 reply, yet no bundle satisfies both profiles.

* `restrictVisibility V R` checks R only where V holds. It distributes over
  intersection, is idempotent, and composes by intersecting visibility sets.
* `BundleSpec.forget V B` requires a single witness in B agreeing on **all**
  visible queries. It preserves correlations among those queries. It is
  idempotent and monotone, with a one-way intersection law.
* `ProvidesSpec.spec a ctx` gives a bundle predicate for fixed context.
  `MonotoneProvidesSpec` requires `a ≤ b` to imply inclusion in the same
  direction. More requirements, fewer alternative profiles, or more known
  cache sizes each give a smaller set. `projected_spec_mono` transfers
  these refinements to individual observations.

## Features and MSR state

[`FeatureNeed.present`](../../../Silmaril/X86/CPUID/Specs/Features/Defs.lean)
checks support and an output bit. `featureResultSpec` leaves other queries
unconstrained. `present_iff` relates its lift to the support check. All feature
coordinates use checked enumeration as described above. An advertisement alone cannot establish that
an instruction is usable in the current OS or execution mode.

`possibleBit B p k i v` asks whether **one** bundle in B both supports
coordinate k under p and returns Boolean value v at bit i. A clear bit
has a witness for `false`. If every bundle rejects the coordinate,
neither value is possible. Two different witnesses may allow both values.
Possibility is monotone in B. For feature coordinates, a possible `true`
is equivalent to the existence of a bundle advertising the feature.

The [indexed API](../../../Silmaril/X86/CPUID/Indexed/Thms.lean) connects
this predicate to `Pages.Data.bit` and proves that either profile's AVX2
selector at 7.0 agrees with `present` given coordinate support.
The [tests](../../../Silmaril/X86/CPUID/Indexed/Tests.lean) exhibit both
RTM values in the union of the selected Haswell profiles. Under active
TSX clearing only `false` remains possible. Intel's named HLE and RTM
selectors then return `some false` at supported 7.0. The AMD profile
has no RTM selector there.

`MSRState` maps 32-bit addresses to optional 64-bit values. A supplied value
asserts the MSR exists. `visibleRead?` combines a state-dependent query filter
with support. `clearBitWhen` constrains any selected output bit on a supported
query when the state predicate holds. `constrain` intersects a bundle set
with a state-dependent effect. It is monotone, idempotent and distributes
over intersection.

### Whole leaves and Limit CPUID Maxval

[`LeafGate.requiresBit group addr bit`](../../../Silmaril/X86/CPUID/Specs/Visibility/Defs.lean)
is a positive gate on any group of input leaves. Inside the group,
`(gate.restrict s p).supports c q` requires **both** a known, set MSR bit
and support under `p`. Outside the group, support is unchanged. The filter
treats every subleaf of a leaf alike. This view retains the raw maximum
probes and replies. `gate.respected p s` selects bundles whose existing
support already obeys the filter.

[The restriction laws](../../../Silmaril/X86/CPUID/Specs/Visibility/Thms.lean)
relate filtered reads to `visibleRead?`. Applying two filters in succession
restricts the policy by their intersection. Repeating one has no further
effect. A bundle respects the intersection exactly when it respects each gate.

**Intel Atom Goldmont, display family 06h, model 5Ch.**
`GoldmontMaxval.Matches p u s c` relates a supplied unrestricted snapshot
`u` to a candidate `c` under the same enumeration. Use it for a core
known to implement Limit CPUID Maxval. The model checks GenuineIntel,
family and model, equal leaf-1 signatures, an unrestricted basic maximum
above 2, and a known `IA32_MISC_ENABLE` value (address `0x1a0`).

| Bit 22 | Required candidate `0.0:EAX` | Supported basic queries |
| --- | --- | --- |
| Clear | Unrestricted maximum | Those supported in `u` |
| Set | 2 | Those supported in `u` with leaf ≤ 2 |

The removal flag `7.1:EBX[3]` (`CPUIDMAXVAL_LIM_RMV`) rules out this
profile. The check uses **the unrestricted snapshot**, as well as the
candidate wherever applicable. If the basic maximum reaches 7, the policy
must allow 7.0. If 7.0 advertises 7.1, that query must also be readable and
the flag clear. An unadvertised subleaf supplies no evidence of removal.
The processor identity and the supplied support assumption matter here.
The model does not infer MSR writability from a missing CPUID flag.

`constrain (GoldmontMaxval.Matches p u) s B` intersects any bundle set B
with the checks above. `Matches.support_iff` proves the table for **every**
basic query from the reported maximum. `constrain_respects` proves a further
intersection with the visibility constraint leaves this set unchanged.
Extended and custom windows retain their own range rules. No equality of
other replies across snapshots or particular fallback value is required.

In the [synthetic example](../../../Silmaril/X86/CPUID/Specs/Examples/Thms.lean),
the unrestricted maximum is 7 and leaf 4 describes caches. With the limit
active, a lawful candidate reports 2 and returns a nonzero leaf-2 alias
at every leaf-4 subleaf, yet every checked read there returns `none`.
The candidate still advertises NX in the extended window. Keeping the
unrestricted maximum while setting the bit is rejected.

Intel SDM revision 093US (September 2026) gives the scope and exact limit.

* [Vol. 4 §2.5, table 2-12](https://cdrdv2-public.intel.com/929363/335592-093-sdm-vol-4.pdf#page=154)
  identifies model 06_5Ch and lists bit 22 with core scope on p. 2-147.
  [Table 2-2, p. 2-23](https://cdrdv2-public.intel.com/929363/335592-093-sdm-vol-4.pdf#page=33)
  gives the applicability conditions and describes the maximum in EAX[7:0].
* [Vol. 1 §21.1.3 and table 21-2, pp. 21-2–3](https://cdrdv2-public.intel.com/929351/253665-093-sdm-vol-1.pdf#page=440)
  identify legacy leaves 0, 1 and 2 and the full EAX[31:0] field. They
  describe the highest-basic-leaf fallback and caution against relying
  on out-of-range data. [Table 21-23, p. 21-32](https://cdrdv2-public.intel.com/929351/253665-093-sdm-vol-1.pdf#page=470)
  defines the removal flag.

### Individual bits and TSX

[Intel's IA32_TSX_CTRL table](https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/technical-documentation/intel-tsx-asynchronous-abort.html)
specifies address `0x122` and bit 1, `TSX_CPUID_CLEAR`. When set, HLE and RTM
report zero in `7.0:EBX` bits 4 and 11. `tsxEffect_bits` proves this consequence
for supported observations. Bit 0 (`RTM_DISABLE`) alone does not activate
this gate. A missing MSR value or clear bit 1 imposes no requirement on
either advertisement. The model does not infer MSR availability, simulate
writes, or specify transaction execution.

## Selected QEMU profiles

[`QemuCpuConfig.satisfies`](../../../Silmaril/X86/CPUID/Specs/Qemu/Defs.lean)
accepts a bundle if one complete alternative accepts it. Each alternative
can constrain vendor, signature, maxima and a list of feature words. Every
listed word must be supported. Its observed 32 bits must contain the required
mask and have no bit in the excluded mask. `required_feature` and
`excluded_feature` derive individual feature conclusions from these checks.

The following are **selected static restrictions** from QEMU 9.2.0 at
[`ae35f033`](https://github.com/qemu/qemu/tree/ae35f033b874c627d81d51070187fbf55f0bf1a7).
Both profiles use GenuineIntel, family 6, model 60 and the configured maxima
`0xd` and `0x80000008`.

| Observation | Haswell-v1 | Haswell-v2 (Haswell-noTSX) |
| --- | --- | --- |
| `1.0:EAX` | `0x306c4` (stepping 4) | `0x306c1` (stepping 1) |
| `1.0:EDX` | FPU, VME, APIC, SSE, SSE2 | Same |
| `1.0:ECX` | SSE3, AVX | Same |
| `80000001.0:EDX` | NX | Same |
| `7.0:EBX` | AVX2, HLE, RTM | AVX2 required, HLE and RTM excluded |

See QEMU's [word coordinates](https://github.com/qemu/qemu/blob/ae35f033b874c627d81d51070187fbf55f0bf1a7/target/i386/cpu.c#L921-L1132),
[model and version properties](https://github.com/qemu/qemu/blob/ae35f033b874c627d81d51070187fbf55f0bf1a7/target/i386/cpu.c#L3204-L3297),
[signature encoding](https://github.com/qemu/qemu/blob/ae35f033b874c627d81d51070187fbf55f0bf1a7/target/i386/cpu.c#L5530-L5624)
and [bit definitions](https://github.com/qemu/qemu/blob/ae35f033b874c627d81d51070187fbf55f0bf1a7/target/i386/cpu.h#L677-L841).
Unlisted bits, host filtering, dynamic changes to maxima, machine options and
accelerator behavior are outside these profiles. `haswellEither_clear`
proves that imposing the active TSX gate on this union selects exactly the
v2 set. This is an intersection of constraints on observations. It does
not describe a CPU changing model or stepping when an MSR is written.

The supplied tables for both alternatives admit 0Dh indices 0, 1 and 3
under the sparse policy. Their leaf-1 XSAVE bit and both component
masks are zero. These policy-lawful tables fail `EnumerationConsistent`.
The checked page at 0D.3 is unavailable and neither bit value is possible
there for either fixed table. The selected profile masks omit XSAVE,
which QEMU's full Haswell definition includes. A restriction on one
witness does not exclude other bundles satisfying the same partial profile.

## CpuInfo extraction

[`CpuInfo`](../../../Silmaril/X86/CPUID/Specs/CpuInfo/Defs.lean) has the ten
public data fields of [Rust cpuid 0.1.1](https://docs.rs/cpuid/0.1.1/cpuid/struct.CpuInfo.html).
The [crate source](https://docs.rs/crate/cpuid/0.1.1/source/src/lib.rs)
also has private feature flags and uses libcpuid. The
[release archive](https://static.crates.io/crates/cpuid/cpuid-0.1.1.crate)
has SHA-256 `a0c4b055219ace68cabfbb8071c4aad068565d11b67e092e151b17b9fd3bdba9`.

`Extraction` fixes a policy, platform information and a replaceable partial
decoder. The supplied decoder uses the following conventions based on the
[Intel SDM, vol. 2, CPUID](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
([searchable instruction tables](https://www.felixcloutier.com/x86/cpuid)).

* `vendor` uses leaf 0 in EBX, EDX, ECX order. `brand` uses extended leaves
  `80000002..80000004` in EAX, EBX, ECX, EDX order. Each word is little-endian.
  Strings stop at NUL, preserve spaces and reject preceding non-ASCII bytes.
* `num_logical_cpus` and `num_cores` use a uniform two-level package model.
  Leaf B indices 0 and 1 must report types 1 and 2 and matching indices in
  ECX. The low 16 bits of EBX give threads per core and configured logical
  processors per package. Both must be positive and division must be exact.
  These are configuration counts. Intel cautions against using EBX to
  enumerate online processors and prefers leaf 1F when available.
* `codename` and `total_logical_cpus` come from `PlatformInfo`. The caller
  supplies the model-database name and system-wide logical count.
* `l1_data_cache`, `l1_instruction_cache`, `l2_cache` and `l3_cache` use
  leaf 4. The decoder accepts split L1 and unified L2/L3. It multiplies
  line size × partitions × ways × sets, adding one to each encoded field
  in unbounded arithmetic. Sizes must be exact KiB (1024 bytes) fitting
  signed 32-bit integers. The crate calls the unit kB.

Every read uses `read?`. Missing mandatory data fails extraction. Cache
enumeration starts at zero with a default budget of 16 reads including the
null-type terminator. An empty, incomplete, duplicate or unsupported table
leaves all sizes unknown. Only a nonempty, terminated, valid table yields
`some 0` for an absent slot. `scan_entry` proves the provenance of each
entry. Other layouts, topology hierarchies and libcpuid heuristics require
a different decoder.

`indicated` requires successful extraction of exactly the requested record.
`compatible` requires successful extraction with all non-cache fields and
all known cache sizes matching. An unknown requested size (`none`) is a
wildcard. A known absence (`some 0`) is binding. For arbitrary partial
field predicates use `Extraction.matching`, which preserves intersection.
[Theorems](../../../Silmaril/X86/CPUID/Specs/CpuInfo/Thms.lean) establish
inclusion of indicated bundles in compatible bundles for **any** decoder.
The worked v2 bundle has a 256 KiB L2. Omitting that size preserves
compatibility and breaks exact indication.
