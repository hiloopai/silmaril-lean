# Standalone x86-64 paging

The model covers ordinary **single-stage** IA-32e four- and five-level
paging. Its reference is the [Intel SDM, volume 3A, Paging][sdm],
especially the tables for 4-level and 5-level paging, access rights, and
accessed and dirty flags. The Lean theorems concern the profile below.
There is no refinement to a processor, kernel, virtual memory implementation
or ISA execution model.

## Geometry

[Semantic definitions][defs] use the following zero-based levels. Each
aligned 4096-byte table holds 512 eight-byte entries. The root is at
level 3 or 4. Each link descends exactly one level.

| Level | Table | Linear address bits | Bit 7 in a present entry | Page offset |
| --- | --- | --- | --- | --- |
| 4 | PML5 | 56–48 | Reserved | — |
| 3 | PML4 | 47–39 | Reserved | — |
| 2 | PDPT | 38–30 | PS, 1 GiB if set | 29–0 |
| 1 | PD | 29–21 | PS, 2 MiB if set | 20–0 |
| 0 | PT | 20–12 | PAT, always a 4 KiB page | 11–0 |

The [geometry laws][thms] reconstruct the low 48 or 57 bits from the
digits and 12-bit offset. The top digit retains the sign bit. Digits
0–255 and 256–511 at the root select different canonical halves. On
arbitrary raw words, the arithmetic ignores bits above the payload.
These operations alone cannot diagnose a noncanonical input.

Physical addresses are bounded by `2^MAXPHYADDR` independently of the
linear mode. A frame certifies alignment and room for its entire extent.
`slot_bounds` covers all eight bytes. `Frame.translate` adds the low
12, 21 or 30 bits to the aligned base, preserves that offset and stays
inside both the frame and the physical width.

## Entry profile

[Codec.Encodes and decode][codec] interpret assembled words. The
[codec laws][codec-laws] prove both directions of successful decoding,
including the equivalence between fitting the entire frame and clearing
bits 51 through MAXPHYADDR. The profile takes a physical width from
32 through 52, EFER.NXE and 1 GiB page support. PAT is available.
CR4.PSE does not gate IA-32e 2 MiB pages.

- With P (bit 0) clear, every other bit is immaterial.
- Present entries carry R/W, U/S, PWT, PCD, A (bits 1–5) and XD (63).
  XD requires NXE. The semantic execute permission is the complement of XD.
- A link takes its next-table base from bits 51–12. A leaf takes the
  frame base from bits 51 down to the first bit above its offset.
  For huge leaves, bit 12 is PAT and bits 20–13 or 29–13 must be zero.
- Leaves also expose D (6), G (8) and the protection-key field (62–59).
  These are observations. All remaining bits are ignored under the
  profile. In particular, bits above 51 are never physical address bits.
- The decoder reports the first violated check in the order XD, level
  and PS support, huge-page padding, physical width. These labels are
  model diagnostics. There is no claim about hardware fault priority.

## Scope and checks

This layer supplies geometry, semantic entries, a many-to-one encoding
relation and a decoder. It does not serialize bytes or choose software
bits for an inverse encoder. Canonical input, the structural map, the
snapshot walk and access checks are separate from this entry layer.

The profile excludes legacy and compatibility address generation, LAM,
HLAT, EPT/NPT, memory encryption bits and extensions that reinterpret
reserved or ignored fields. There is no control-register setup, feature
discovery, TLB, PCID, memory-type resolution or fault delivery.

Run the [executable entry cases][checks] and replay the kernel environment
using the repository's pinned toolchain.

```sh
lake build --wfail +Silmaril.Machine.X86.Paging.Codec.Checks
lake env leanchecker --fresh Silmaril.Machine.X86.Paging.Codec.Checks
```

[sdm]: https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html
[defs]: ../../../../Silmaril/Machine/X86/Paging/Defs.lean
[thms]: ../../../../Silmaril/Machine/X86/Paging/Thms.lean
[codec]: ../../../../Silmaril/Machine/X86/Paging/Codec/Defs.lean
[codec-laws]: ../../../../Silmaril/Machine/X86/Paging/Codec/Thms.lean
[checks]: ../../../../Silmaril/Machine/X86/Paging/Codec/Checks.lean
