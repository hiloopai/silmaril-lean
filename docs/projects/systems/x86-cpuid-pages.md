# CPUID pages

Import [Silmaril.X86.CPUID.Pages](../../../Silmaril/X86/CPUID/Pages.lean).
The [codec](../../../Silmaril/X86/CPUID/Pages/Other.lean) preserves every output
bit for every input pair. Select a manual profile when interpreting the words.
The profile, actual machine support and legality of a reply are separate questions.

```lean
open Silmaril.X86.CPUID Silmaril.X86.CPUID.Pages

def features : PageId.At .structuredFeatures 0 := decode ⟨7, 0⟩ ⟨2, 32, 0, 0⟩
example : features.flag? .intel "avx2" = some true := by decide
example (x : PageId.At .structuredFeatures 1) : x.flag? .intel "avx2" = none :=
  Data.avx2_other 1 (by decide) .intel x
example (q : CPUIDQuery) (w : CPUIDWords) :
    WordCodec.encode (WordCodec.decode w : Data q) = w := by simp
```

## Indexed replies and register codecs

* `decode q w : Data q` and `encode x : CPUIDWords` are inverses for fixed `q`.
  `Data.query` recovers both input words, even for leaves that ignore ECX.
  Store `Σ q, Data q` for heterogeneous observations. Four output words alone
  need not determine either input.
* `PageId.At id n` abbreviates `Data (id.query n)`. Each function and subfunction
  has a distinct index, including the three brand chunks and the two Intel
  topology functions. `PageId.ofQuery_query` proves the function mapping round
  trips. `PageId.has_layout` proves that every named ID has a subleaf-zero
  layout in at least one profile for arbitrary outputs.
* `WordCodec` exposes `toWords`, `ofWords`, `of_to` and `to_of`. There are
  instances for `Data q`, `Leaf0Page` and `Leaf1Page`. Import [`Silmaril.X86.CPUID`](x86-cpuid.md)
  to derive a `Bijection` to `Registers Sets.output` through these inverses.
  `Payload12.pack` and `unpack` separately identify the three-word vendor
  payload with `VendorTriple` and yield the codec for `Registers Sets.vendor`
  in **EBX, EDX, ECX** order.
* [Leaf 0](../../../Silmaril/X86/CPUID/Pages/Leaf0.lean) also preserves EAX.
  `cpuid_string! "GenuineIntel"` checks the decoded literal's UTF-8 byte size,
  then the constructor requires a proof that the byte array has size 12.
  `"é0123456789"` fits. Arbitrary bytes, including invalid UTF-8, enter through
  the byte constructor or `unpack`.
* [Leaf 1](../../../Silmaril/X86/CPUID/Pages/Leaf1.lean) has four distinct word
  types and reversible conversions to `Leaf1` and `CPUIDWords`. Its Intel
  layout includes ECX[31] as the hypervisor convention. The AMD table marks
  Intel-only fields separately. The signature projection uses the base family
  to decide whether to add the extended family (15) or prepend the extended
  model (Intel 6 or 15, AMD 15). It uses natural-number arithmetic even for
  fabricated signatures. The raw family, model, stepping and seven feature
  accessors are proved equal to the corresponding `Leaf1` helpers.

## Reading a layout

[Schema](../../../Silmaril/X86/CPUID/Pages/Schema.lean) describes each output
word with a checked partition. `Data.schema?` selects by profile, function,
subfunction and relevant output tags. The [Intel](../../../Silmaril/X86/CPUID/Pages/Intel.lean)
and [AMD](../../../Silmaril/X86/CPUID/Pages/AMD.lean) tables give the exact,
case-sensitive selector names and ranges. `Data.lookup?` resolves a name to
an output and a bounded slice. `Data.field?` reads the unsigned encoding.
`Data.flag?` accepts only single-bit selectors. A set flag reports the bit
even when its meaning is negative, such as an unavailable performance event.

| Observation | Meaning |
| --- | --- |
| `schema? = none` | This profile has no layout for the query. All words remain accessible. |
| `role? = some (.named name)` | The bit belongs to a named field. |
| `role? = some .reserved` | The description explicitly reserves or leaves unused this position. No zero constraint is imposed. |
| `role? = some .unlisted` | The table gives no interpretation for this position in this record. |
| `flag? = none` | No such single-bit selector. A clear named flag gives `some false`. |
| `nullRecord? = some .terminator` | A local end marker in a cache, topology, SGX or PCONFIG enumeration. |
| `nullRecord? = some .hole` | Invalid translation entry. Continue through the maximum subleaf. |

A layout describes the encoding even on a null record. Absence of a null
marker is no proof of validity. Check function maxima, resource and state
bitmaps, nonzero counts, feature dependencies and any operating-system or
model-specific enables separately. The module does not execute CPUID, walk
an oracle, infer vendor identity, or enforce those cross-query conditions.
Use `CPUIDImplementation.page?` from the CPUID root for the
[shared enumeration checks](x86-cpuid-specs.md#checked-enumeration)
on 07H and 0DH. Other pages rely on the supplied policy. A missing
checked page and a missing selector on a present page have different
causes. Inspect the page before calling `flag?` to distinguish them.

## Function survey

The tables survey basic and extended functions in Intel SDM chapter 21
and AMD APM Volume 3 Appendix E, with the supplements below. There are **56 named IDs**. All function numbers below are hexadecimal.
Subfunction numbers are decimal. A dash means ECX is ignored for layout
selection. An index range describes a format, with its actual extent determined
by the processor. Selector coverage is representative. The tables do not enumerate
every possible field, bitmap value, processor revision or vendor extension.

### Basic functions

| EAX | ECX | Interpretation |
| --- | --- | --- |
| 00, 01 | — | Maximum and vendor, version, APIC ID space, CLFLUSH units, ECX/EDX feature flags |
| 02, 03 | — | Legacy descriptor bytes and serial number halves |
| 04 | index | Cache type and level, addressable IDs, line, partitions, ways, sets, flush scope and inclusivity |
| 05, 06 | — | MONITOR range, MWAIT extensions and C-states, thermal, power and hardware feedback fields |
| 07 | 0, 1, 2 | Full 32-bit maximum at 0, structured feature words at 0 and 1, mitigation flags at 2. AMD describes 0 and 1. |
| 09, 0A | — | DCA capability, counter count and width, unavailable events, fixed counters |
| 0B, 1F | level | Shift, EBX[15:0] count, level number/type and x2APIC ID. AMD 0B describes levels 0 and 1. |
| 0D | 0, 1, 2–62 | XCR0 and sizes, XSAVE instruction flags and XSS, component sizes/offsets and attributes |
| 0F, 27 | 0, 1 | Monitoring resources, maximum RMID, scale, counter width and events |
| 10, 28 | 0, 1, 2, 3, 5, 6 | Allocation resources, L3/L2 CAT, memory and cache bandwidth, resource priority. AMD 10 describes 0 and 1. |
| 12 | 0, 1, ≥2 | SGX capabilities, attributes, type-tagged EPC section address and size |
| 14 | 0, 1 | Processor Trace capabilities, address ranges, periods and triggers |
| 15, 16 | — | TSC ratio and ECX crystal frequency in Hz, three 16-bit frequencies in MHz |
| 17 | 0, 1–3 | SoC vendor, project, stepping, then three brand chunks |
| 18 | 0, ≥1 | Maximum, then translation type, page sizes, level, ways, sets and sharing |
| 19, 1A | —, 0 respectively | Key Locker capabilities, then native model and core type |
| 1B, 1C | index, — respectively | Type-tagged PCONFIG targets, then last branch record capabilities |
| 1D, 1E | 0, 1 | Tile palette limit and geometry, TMUL limits and AMX instruction flags |
| 20, 21 | 0 | History reset, TDX guest signature in EBX/EDX/ECX |
| 23 | 0–5 | Subleaf mask, counters, reload/trigger masks, events, PEBS record format and distribution masks |
| 24 | 0, 1 | AVX10 version and auxiliary flags |

Intel reserves 08, 0C, 0E, 11, 13 and 22. The cited tables give no layout
for 25 or 26. Leaf 21 is allocated to TDX modules and has no native processor
feature interpretation. The AMD basic profile follows E.3 through 10.
Hypervisor-specific functions and other vendors' private ranges remain raw.

### Extended functions

| EAX | ECX | Interpretation |
| --- | --- | --- |
| 80000000, 80000001 | — | Extended maximum, AMD vendor and signature, extended features including NX, long mode, SVM and topology extensions |
| 80000002–80000004 | — | Three indexed 16-byte chunks. `Data.brandBytes` returns all 48 bytes in order. |
| 80000005 | — | AMD L1 data/instruction cache and TLBs. Lines per tag occupy bits 15:8. |
| 80000006 | — | L2 line size, encoded associativity and KiB. AMD adds TLBs, lines per tag and L3 size in 512 KiB units. |
| 80000007, 80000008 | — | Invariant TSC, AMD power/RAS, physical/linear/guest widths, AMD thread count minus one, APIC ID size and RDPRU limit |
| 8000000A | — | SVM revision, ASIDs, nested paging and virtualization capabilities |
| 80000019–8000001C | — | 1 GiB TLBs, instruction optimizations, instruction-based sampling and lightweight profiling |
| 8000001D | cache index | AMD cache geometry and inclusivity. EAX[31:26] and EDX[2] are reserved. |
| 8000001E, 8000001F | — | Compute units and nodes, SME/SEV/SNP, C-bit, address reduction and guest limits |
| 80000020 | 0, 1, 2, 3, 5, 7, 8 | AMD PQOS resources, bandwidth enforcement, events, assignable counters and global limits |
| 80000021–80000023 | — | Extended feature flags, performance counters and debug, multi-key encrypted memory |
| 80000025 | — | RMP segment sizes and capabilities, enhanced SMT protection |
| 80000026 | level | Extended topology and core-level rank, native model and core type |

Intel describes 80000000–80000008 except 80000005. AMD reserves 80000009,
8000000B–80000018 and 80000024 in this edition. An omitted ID or subleaf
has the same reversible `Data q` codec as a listed one.

## Interpretation details

* `Data.avx2` accepts only 07.0. `Data.avx2_eq` and `Data.avx2_other`
  establish the table behavior in both profiles for every leaf-7 input.
  `Data.xcr0` combines 0D.0 EDX:EAX and `Data.xss` combines 0D.1 EDX:ECX.
  The current XSS table reserves the high half. The combined bitmap preserves
  those bits. Bit 63 is outside the component walk. AMD specifically describes
  YMM, CET and LWP components. Other component attributes are left unlisted.
* `Data.cacheBytes?` adds one to each deterministic-cache geometry field in
  `Nat` before multiplication. It skips null/unknown cache types and AMD
  fully associative entries where the set count is undefined. EDX[0] set
  means propagation of invalidation to lower caches is **not guaranteed**.
  `Data.descriptorBytes` skips AL, any register with bit 31 set, and null codes.
* `Data.tscHz?` returns the exact pair (ECX × EBX, EAX) when all three are
  nonzero. EDX is reserved. Basic 16 reports independent frequency estimates.
* Intel 10.0 uses EBX for CAT. AMD APM E.3.13 and Volume 2 table 19-10
  place L3Alloc at EDX[1], while the prose in §19.4.1 specifies EBX.
  The AMD profile exposes `l3AllocTable` (EDX[1]) and `l3AllocProse`
  (EBX[1]) and leaves `catL3` absent. Consult product documentation before
  deciding support. AMD's overlapping reserved rows
  for monitoring counters, CET components and node IDs are read with the
  explicitly named bits taking precedence. AMD 80000020.0 lists capabilities
  at bits 4 and 6 without corresponding resource layouts in E.4.18.
* Intel's ISA extensions reference supplements 06, 07.1–2, 0D.0, 1E,
  23.0 and 24.1. These include future features. Both Intel references now
  reserve 24.0 EBX[18:16] at 111b. The selector table therefore gives no
  individual vector-length flags there.

## Reusable bitfields

[Silmaril.Prelude.Bitfield.Decl](../../../Silmaril/Prelude/Bitfield/Decl.lean)
has no x86 or register dependencies.

```lean
open Silmaril.Bitfield

bitset_decl Control : 16 {
  mode : 0 + 2 { off = 0, on = 2 }, ready @ 2, _ : 3 + 13
}

example (x : Control) : (Control.mode.set x .on).mode = .on := by simp
example : Native.extract (0x1234 : UInt16) (Slice.ofNat 4 8) = 0x23 := by decide
```

A declaration names a fresh 8-, 16-, 32- or 64-bit structure with reversible
`ofWord` and `toWord`. Entries run in ascending bit order. Fields have fresh
`Value` types containing exactly their declared number of bits, with checked
named codes. Flags use `Bool`. Each named entry has a bounded `range`, a
setter and a `get_set` theorem. Reserved spans contribute to the mask and
survive conversion and disjoint updates. The macro rejects gaps, overlaps,
empty spans, duplicate names, out-of-range codes and unsupported widths.
The table-only `bit_layout%` marks gaps unlisted. Both produce a kernel-checked
`Layout.complete` certificate with bounds, disjointness and coverage theorems.

[Native](../../../Silmaril/Prelude/Bitfield/Defs.lean) operates directly on
`UInt8`, `UInt16`, `UInt32` and `UInt64`. Shift counts and bit indices are
bounded by `Fin w`. The low mask shifts all ones by `w - n`, including zero
for a full-width field. Extraction zero-extends. Replacement takes only the
low `n` bits. The [laws](../../../Silmaril/Prelude/Bitfield/Thms.lean) relate
these operations to `BitVec.extractLsb'`, Boolean operations and shifts,
including read-after-write, write-back and disjoint-field preservation.

## Verification

Build the public entry point and the two suites of positive and negative
[page](../../../Silmaril/X86/CPUID/Pages/Examples.lean) and
[bitfield](../../../Silmaril/Prelude/Bitfield/Examples.lean) examples with
the repository's pinned toolchain.

```sh
lake build --wfail +Silmaril.X86.CPUID.Pages +Silmaril.X86.CPUID.Pages.Examples \
  +Silmaril.Prelude.Bitfield.Examples
```

For the register, execution and Specs tests use the [combined checks](x86-cpuid.md#targeted-checks).

## Pinned sources

The digests are SHA-256 of the linked files. The manuals are the authority for
the survey. Linux supplies the guest signature word order for leaf 21.

| Reference | SHA-256 |
| --- | --- |
| [Intel SDM Vol. 1, 253665-093US, September 2026](https://cdrdv2-public.intel.com/929351/253665-093-sdm-vol-1.pdf), ch. 21 tables 21-4–21-98 and ch. 13 | `f6ffc430dfa2dada4f791b1ecb462810e59827befe9a9c23f9160941eea642f9` |
| [Intel SDM Vol. 2A, 253666-093US](https://cdrdv2-public.intel.com/929353/253666-093-sdm-vol-2a.pdf), CPUID, p. 3-203 | `87c5acb6f27e24d9d364841a0d2346c91a8482e36f403409954e2d2a8c817bac` |
| [Intel Architecture Instruction Set Extensions and Future Features Programming Reference, 319433-063, November 2026](https://cdrdv2-public.intel.com/932753/319433-063-architecture-instruction-set-extensions-programming-reference.pdf), table 1-3 | `cd8c4e425eb748fae108d58bbe35e03d56496fe1ee84cf8736da6fca03a4ef48` |
| [AMD64 APM Vol. 3, 24594 rev. 3.39, October 2026](https://kib.kiev.ua/x86docs/AMD/AMD64/24594_APM_v3-r3.39.pdf), Appendix E.3–E.5 | `b598514b19f204d973040d9867a7ffc48c949009a8b3dc86b20c9188e721ee45` |
| [AMD64 APM Vol. 2, 24593 rev. 3.46, October 2026](https://kib.kiev.ua/x86docs/AMD/AMD64/24593_APM_v2-r3.46.pdf), §19.4 | `e4130d5aa26227b6a116d75af9e0f6e5adb4c034ff0d49a3c0fe73c3f49794cf` |
| [Linux v6.19 kcpuid table](https://github.com/torvalds/linux/blob/05f7e89ab9731565d8a62e3b5d1ec206485eeb0b/tools/arch/x86/kcpuid/cpuid.csv#L589-L594) | `389f1e325234d572446ec975a71f0a90962e790461b8f6ee0a20611462e90882` |
