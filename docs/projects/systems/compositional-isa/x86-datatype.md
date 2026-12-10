# x86 datatype views

## Raw lanes and bytes

Import [Packed.Defs](../../../../Silmaril/X86/Datatype/Packed/Defs.lean) for
the executable codec or [Packed.Thms](../../../../Silmaril/X86/Datatype/Packed/Thms.lean)
for its laws. The namespace is `Silmaril.X86.Datatype`.

A `Packed bits width` witness requires positive lane width and exact
divisibility. The carrier remains `BitVec bits`. The index ranges over
`Fin (bits / width)` and `width_eq` proves that the lane count times
the lane width equals the image width. Zero total bits give an empty view.

* `get_eq_extract` identifies lane `i` with the slice starting at
  `i * width`, the convention of the [AVX accessor](../../../../Silmaril/X86/Features/Ext/Avx/Semantics.lean).
  Reads and writes reuse [PackedNat](../../../../Silmaril/Prelude/PackedNat/Defs.lean).
* `get_put`, `get_put_ne` and `put_get` prove replacement, preservation
  of every other lane, and identity when writing back a read.
* `get_pack` and `pack_get` prove both directions of the correspondence
  between a whole image and a family of lanes. `ext` proves uniqueness.
* With width eight, `toBytes` and `ofBytes` take an explicit byte order.
  The byte family has exactly `bits / 8` entries. Index zero selects the
  low byte in little-endian order and the high byte in big-endian order.
  `toBytes_eq_extract` gives the bit offset. Both round trips hold even
  for uninterpreted bits. Use `List.ofFn` to enumerate the bytes.

The codec orders the entire image. It says nothing about physical register
size, address, alignment, padding, which lanes an operation uses, or what
happens to the other lanes. It imports no instruction or memory model.

[Executable examples](../../../../Silmaril/X86/Datatype/Packed/Examples.lean)
check both byte orders, replacement and rejection of a partial tiling.

```sh
lake build --wfail +Silmaril.X86.Datatype.Packed.Examples
lake env leanchecker --fresh Silmaril.X86.Datatype.Packed.Examples
```

## Typed interpretations

* [Catalog.Codec](../../../../Silmaril/X86/Datatype/Catalog/Codec.lean)
  provides `Scalar.Storage`, `ofBits`, `toBits` and `Layout.get/put/pack`.
  `Layout.lanes` and `Layout.bytes` supply the raw witnesses above.
* [Catalog.Rows](../../../../Silmaril/X86/Datatype/Catalog/Rows.lean)
  provides the ordered tables, checked lookup and enumeration.
* [Catalog.Defs](../../../../Silmaril/X86/Datatype/Catalog/Defs.lean)
  adds interpretation, classification and validation.
* [Catalog.Thms](../../../../Silmaril/X86/Datatype/Catalog/Thms.lean)
  exposes the laws. Executable definitions do not import this proof header.

A dedicated packed-byte, packed-word or packed-binary64 interface gives
readable names at a call site. An alias of `BitVec 256` alone cannot select
one of these meanings. Separate classes inferred from the image would
compete, and a lane width of 64 still leaves unsigned, signed and floating
point readings open. Instead, name a layout locally, for example
`Layout.ints .byte 32`, `Layout.ints .word 16` or `Layout.full .double 4`.
Pass that witness and a `Numeric.Signedness` explicitly. Fixed signedness in
a row takes precedence. The signedness argument has no effect on FP or BCD.
There are no new coercions or literal instances.

`Layout.bits = scalar.width * slots`. The generic lane index is a bounded
natural number. `slot_count` identifies its bound with `slots`. Typed access
covers **every** slot, even inactive ones. Both scalar codec round trips,
both typed packing round trips and the replacement and frame laws hold on
all bit patterns. The `Value` returned by `decode?` is a semantic projection.
For lossless re-encoding keep the image or the full family of typed storage
slots, including unused fields.

The [examples](../../../../Silmaril/X86/Datatype/Catalog/Examples.lean)
read the low 32 bits of `0x3FF0000080000000#256` as −2147483648,
2147483648 or binary32 negative zero. The low 64 bits give a binary64
encoding. Replacing the low binary32 slot with a quiet NaN leaves the
upper bits intact.

## Availability and encoding checks

`Implementation` assigns a `Profile` to each source row. The caller supplies
the vendor, revision and feature assumptions by choosing that function.
Profiles can narrow the intrinsic support set. A different numerical
reading, such as the 80287 treatment of some extended images, needs a
separate interpreter over the same lossless storage.
Rows with identical layouts can have different profiles.
`Profile.diagram` enables inspection of every row, accepts arbitrary unused
bits and adds no reservations. It is an analysis premise. It describes no
specific processor or operating system.

`Layout.issue?` reports the first failure in this order.

1. The format is reserved by the profile, unimplemented, or disabled by a
   feature gate. These are three distinct availability states.
2. The profile reserves this image, or requires zero inactive bits and
   `Layout.upper` is nonzero. The result is `reservedEncoding`.
3. An active scalar fails an intrinsic check. Extended precision and BCD
   are checked from the lowest active slot upward.

`valid_iff` characterizes acceptance without relying on the order of checks.
`decode?_isSome` proves that decoding succeeds exactly for accepted images
at active indices. `decode?_put_ne` preserves another slot's interpretation
when both images are accepted. A profile can reserve the *entire* image
after any write, so a semantic frame law needs those premises.

### Scalar meanings

* Integer views use [Integer](../../../../Silmaril/Numeric/Integer.lean),
  including its machine-word bridges, two's complement and unsigned readings.
  Half, single and double use [Binary16/32/64](../../../../Silmaril/Numeric/Ieee754/Defs.lean).
  Every pattern is intrinsically valid, including both zeros and every NaN
  payload. `allPatterns_issue` and `valid_diagram` give the corresponding laws.
* [Extended80](x87-extended80.md) uses the 80387+ support test.
  Unnormals, pseudo-infinities and pseudo-NaNs return `unsupportedExtended`.
  Accepted pseudo-denormals retain their original encoding. Use the
  existing FP carrier's `datum` only after acceptance.
* BCD uses the low nibble first. Every digit must be below ten. The
  unpacked byte uses one digit, the packed byte two, and the x87 image
  eighteen in bits 71–0. Bit 79 is the x87 sign, including for zero.
  The result uses [Decimal.Number](../../../../Silmaril/Numeric/Ieee754/Decimal.lean)
  with coefficient Σ Dᵢ 10ⁱ and exponent zero. `coefficient_bound` proves
  the magnitude is below 10 to the power of the digit count. No IEEE
  decimal interchange encoding or rounding is involved.
* `Bcd.unused` extracts bits 7–4 of the unpacked byte or 78–72 of the
  x87 image. The `bcdUnused` rule can require zero or leave them
  unspecified. Intel §4.7 permits arbitrary high nibbles for unpacked
  addition/subtraction and requires zero for multiplication/division.
  It treats the seven x87 bits as don't-care. Table 4-4's exact
  `FFFFC000000000000000` indefinite is classified before the unused-bit
  and digit checks. Indefinite, invalid digits and reserved images yield
  no numeric result.

## Source and coverage

Christian Ludloff, [sandpile.org, x86 architecture, datatypes](https://www.sandpile.org/x86/datatype.htm).
Accessed 2026-12-10. The page has no numbered revision. HTTP Last-Modified
was 2026-12-08 10:09:15 UTC, ETag `"1a279-6621c88e72206"`. The 107129
downloaded bytes have SHA-256
`d380e518c6ac313c77a4a2e6aafa9467fab13bfede41d7816e3403357913bbf6`.

The scalar fields and legacy SIMD terminology were checked against the
[Intel SDM vol. 1](https://cdrdv2-public.intel.com/671436/253665-sdm-vol-1.pdf),
253665-078US, December 2022, §§4.2, 4.6–4.8, 8.2.2, Figure 4-9 and
Tables 4-4 and 8-3. PDF SHA-256
`7aca6a3e847520c4a1b2f1230da74ae3837757bc49288f5c895a6b003371d051`.
For x87 BCD the prose in §4.7 mixes byte numbering conventions. The bit
diagram fixes digit 17 in bits 71–68 and the sign at bit 79.

All 56 diagrams were available. The table below follows the nine headings
in document order. The first column identifies the exact Lean lookup, e.g.
`Group.avx.row? 7`. Only lookup is one-based. `Row.index` and lane indices
start at zero. `Row.count`, `distinct`, `mem_all`, `lookup` and `nonempty`
establish enumeration, uniqueness, lookup and positive active count for
the Lean table. Correspondence to the HTML is a source comparison outside
the kernel.

### Reading the inventory

The payload column names the scalar family. `i` is signed, `u` unsigned
and `i/u` selects either. The image size is in bits. Active slots form a
low prefix. A dash means no additional ambiguity identified in that row.

| Note | Source ambiguity or limit | Interpretation |
|---|---|---|
| B | BCD fields marked reserved | Preserve the bits and select the unused-bit rule explicitly. |
| I | No integer signedness given | Offer both readings. |
| L | Only low bit positions printed | Use the labeled lane width and the stride between adjacent positions. |
| M | 128-bit diagrams under MMX | Keep the heading. Intel §4.6 distinguishes 64-bit MMX from 128-bit XMM storage. |
| R | Upper slots marked reserved | Only slot zero is active. Preservation, zeroing and operand size for individual instructions are unspecified here. |
| V | MVEX implementation unspecified | Retain distinct rows. Availability requires an explicit premise. |
| X | Extended precision reading depends on revision | Apply the 80387+ support test and retain all raw images. |

| Lookup | Diagram | Image bits | Payload | Active/slots | Notes |
|---|---|---:|---|---:|---|
| integer 1 | signed byte | 8 | i8 | 1/1 | — |
| integer 2 | signed word | 16 | i16 | 1/1 | — |
| integer 3 | signed dword | 32 | i32 | 1/1 | — |
| integer 4 | signed qword | 64 | i64 | 1/1 | — |
| integer 5 | unsigned byte | 8 | u8 | 1/1 | — |
| integer 6 | unsigned word | 16 | u16 | 1/1 | — |
| integer 7 | unsigned dword | 32 | u32 | 1/1 | — |
| integer 8 | unsigned qword | 64 | u64 | 1/1 | — |
| integer 9 | BCD | 8 | unpacked | 1/1 | B |
| integer 10 | packed BCD | 8 | pair | 1/1 | — |
| fp 1 | half real | 16 | binary16 | 1/1 | — |
| fp 2 | single real | 32 | binary32 | 1/1 | — |
| fp 3 | double real | 64 | binary64 | 1/1 | — |
| fp 4 | extended real | 80 | extended80 | 1/1 | X |
| fp 5 | word integer | 16 | i16 | 1/1 | — |
| fp 6 | short integer | 32 | i32 | 1/1 | — |
| fp 7 | long integer | 64 | i64 | 1/1 | — |
| fp 8 | packed BCD | 80 | decimal80 | 1/1 | B |
| mmx 1 | packed byte | 64 | i/u8 | 8/8 | I |
| mmx 2 | packed word | 64 | i/u16 | 4/4 | I |
| mmx 3 | packed dword | 64 | i/u32 | 2/2 | I |
| mmx 4 | qword | 64 | i/u64 | 1/1 | I |
| mmx 5 | packed byte | 128 | i/u8 | 16/16 | I, M |
| mmx 6 | packed word | 128 | i/u16 | 8/8 | I, M |
| mmx 7 | packed dword | 128 | i/u32 | 4/4 | I, M |
| mmx 8 | packed qword | 128 | i/u64 | 2/2 | I, M |
| sse 1 | scalar single FP | 128 | binary32 | 1/4 | R |
| sse 2 | packed single FP | 128 | binary32 | 4/4 | — |
| sse2 1 | scalar double FP | 128 | binary64 | 1/2 | R |
| sse2 2 | packed double FP | 128 | binary64 | 2/2 | — |
| f16c 1 | packed half FP | 64 | binary16 | 4/4 | — |
| f16c 2 | packed half FP | 128 | binary16 | 8/8 | — |
| avx 1 | packed byte | 256 | i/u8 | 32/32 | I, L |
| avx 2 | packed word | 256 | i/u16 | 16/16 | I |
| avx 3 | packed dword | 256 | i/u32 | 8/8 | I |
| avx 4 | packed qword | 256 | i/u64 | 4/4 | I |
| avx 5 | scalar single FP | 256 | binary32 | 1/8 | R |
| avx 6 | scalar double FP | 256 | binary64 | 1/4 | R |
| avx 7 | packed single FP | 256 | binary32 | 8/8 | — |
| avx 8 | packed double FP | 256 | binary64 | 4/4 | — |
| mvex 1 | packed dword | 512 | i/u32 | 16/16 | I, V |
| mvex 2 | packed qword | 512 | i/u64 | 8/8 | I, V |
| mvex 3 | scalar single FP | 512 | binary32 | 1/16 | R, V |
| mvex 4 | scalar double FP | 512 | binary64 | 1/8 | R, V |
| mvex 5 | packed single FP | 512 | binary32 | 16/16 | V |
| mvex 6 | packed double FP | 512 | binary64 | 8/8 | V |
| evex 1 | packed byte | 512 | i/u8 | 64/64 | I, L |
| evex 2 | packed word | 512 | i/u16 | 32/32 | I, L |
| evex 3 | packed dword | 512 | i/u32 | 16/16 | I |
| evex 4 | packed qword | 512 | i/u64 | 8/8 | I |
| evex 5 | scalar half FP | 512 | binary16 | 1/32 | R, L |
| evex 6 | scalar single FP | 512 | binary32 | 1/16 | R |
| evex 7 | scalar double FP | 512 | binary64 | 1/8 | R |
| evex 8 | packed half FP | 512 | binary16 | 32/32 | L |
| evex 9 | packed single FP | 512 | binary32 | 16/16 | — |
| evex 10 | packed double FP | 512 | binary64 | 8/8 | — |

The inventory covers the pinned page. It does not enumerate all x86
instruction encodings or imply a vendor feature matrix. For example, the
F16C images contain four or eight half values. A scalar AVX diagram
shows 256 bits with one active value. Neither fact specifies a physical
register's capacity, the size of a memory access, a mask, or an update to
an overlapping register. Intel describes x87 packed BCD as a memory
format. Its ten encoded bytes carry no address or ABI slot information.
No ISA consumer, kernel behavior or hardware conformance is modeled here.

## Catalog checks

```sh
lake build --wfail +Silmaril.X86.Datatype.Packed.Examples +Silmaril.X86.Datatype.Catalog.Examples
find Silmaril/X86/Datatype Silmaril/Proofs/X86/Datatype -name '*.lean' |
  sed 's@/@.@g; s/\.lean$//' | lake env xargs -n 1 -P 3 leanchecker --verbose
lake env leanchecker --fresh Silmaril.X86.Datatype.Catalog.Examples
```
