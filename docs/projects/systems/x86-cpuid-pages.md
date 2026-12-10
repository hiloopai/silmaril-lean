# X86 CPUID pages

The public entry point is `Silmaril.X86.CPUID.Pages`.  It builds on the
lossless `CPUIDWords`, `CPUIDQuery`, `CPUID.Leaf0` and `CPUID.Leaf1` types from
`Silmaril.X86.CPUID.Defs`, without changing those existing modules.

## Coverage

| CPUID query family | Typed view | Lossless raw fallback |
| --- | --- | --- |
| `0H` | `Leaf0Page`, `Payload12`, checked vendor literals | yes |
| `1H` | `Leaf1Page`, EAX version fields, EBX topology fields, ECX/EDX feature bits | yes |
| `2H` | `LegacyCacheDescriptorsPage` and descriptor bytes | yes |
| `4H`, `8000001DH` | `DeterministicCachePage` (cache type, level, geometry, inclusiveness) | yes |
| `7H` | `StructuredFeaturesPage` (subleaf and common feature bits) | yes |
| `BH`, `1FH` | `TopologyPage` (shift, logical count, level type, x2APIC ID) | yes |
| `DH` | `XSavePage` (XSAVE sizes and feature mask) | yes |
| `FH`, `14H`, `18H` | named `PageId`s; raw word preservation | yes |
| `15H` | `TimingPage` (TSC ratio and crystal frequency) | yes |
| `16H` | `ProcessorFrequencyPage` | yes |
| `80000000H` | named maximum-page ID | yes |
| `80000001H` | `AmdFeaturesPage` (SVM, NX, long mode, and related bits) | yes |
| `80000002H`–`80000004H` | `BrandChunk` and little-endian bytes | yes |
| `80000005H`–`80000006H` | `AmdCacheInfoPage` (L1/L2/L3 geometry fields) | yes |
| `80000008H` | `AmdAddressWidthPage` | yes |

The decoder `TypedPage.decode` selects a typed family only by the recognized
leaf number.  It retains the complete query, including subleaf, and all four
words in `RawPage` for an unrecognized family.  Typed views retain their raw
words too, so reserved bits can be inspected instead of being silently erased.

## API notes

* `Word8`, `Word16`, `Word32` and `Word64` are named `BitSet` widths declared
  by the checked `bitset_decl` macro.
* `BitSet.slice`, `updateSlice`, and Boolean/shift operations are direct
  wrappers over the existing `BitVec` operations; the companion theorems expose
  those definitions for rewriting.
* `WordCodec` gives every typed page a lossless `CPUIDWords` conversion with
  both directions proved by round-trip laws.
* `Payload12.ofString! "GenuineIntel"` (and the AMD/Centaur constants) uses a
  compile-time proof that the literal has exactly twelve bytes.  The payload
  itself is not restricted to ASCII.

## References

* Intel, *Intel® 64 and IA-32 Architectures Software Developer’s Manual*, Vol.
  2, CPUID instruction reference: <https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html>
* AMD, *AMD64 Architecture Programmer’s Manual*, Vol. 3, CPUID: <https://www.amd.com/en/support/tech-docs/software>
* OSDev Wiki, *CPU Registers x86-64* (register naming context):
  <https://wiki.osdev.org/CPU_Registers_x86-64>
