# Pure x86 register intrinsics

[FP.Defs](../../../../Silmaril/X86/Intrinsics/FP/Defs.lean) and
[FP.Thms](../../../../Silmaril/X86/Intrinsics/FP/Thms.lean) use the namespace
`Silmaril.X86.Intrinsics`. The input and output images end at the selected
width. The functions do not read memory, decode instructions, update flags in
a processor, test features or model latency.

## Reference and coverage

* [Intel SDM Vol. 2, 325383-078US, December 2022](https://cdrdv2-public.intel.com/671110/325383-sdm-vol-2abcd.pdf)
  (SHA-256 `f117cb21ce1f3b6258f5ce5f786e91665a133bf55e7bc2dc8cae843b56e4fb8e`).
  See each named mnemonic's opcode/CPUID table and Operation section.
* [Intel XED v2025.03.02](https://github.com/intelxed/xed/tree/1bdc793f5f64cf207f6776f4c0e442e39fa47903/datafiles)
  supplies a supplementary inventory of operand forms and ISA sets, including
  extensions newer than the SDM edition. A register form here may have an
  immediate or a mask. A memory alternative is always outside the model.

The table lists the implemented mathematical families. Braces denote alternative
suffixes. SS, SD and SH have a scalar XMM destination. PS, PD and PH are packed.
The feature column names instruction prerequisites in the indicated encoding.
It assumes usable register state. The functions accept mathematical parameters
independently of encoding legality.

| Register forms | Features and widths | Entry |
| --- | --- | --- |
| ADD, SUB, MUL, DIV, SQRT × {PS,SS,PD,SD} | Legacy SSE single, SSE2 double, XMM | `FP.arith` |
| V-prefixed forms above | VEX AVX, packed XMM/YMM | `FP.arith` |
| VFMADD, VFMSUB, VFNMADD, VFNMSUB × {132,213,231} × {PS,SS,PD,SD} | VEX FMA + AVX, packed XMM/YMM | `FP.fused` |
| VFMADDSUB, VFMSUBADD × {132,213,231} × {PS,PD} | VEX FMA + AVX, XMM/YMM | `FP.fused` |
| EVEX variants of these V-prefixed families | AVX512F, add AVX512VL for packed XMM/YMM | same entries |
| PH/SH versions of the EVEX families above | AVX512_FP16, add AVX512VL for packed XMM/YMM, alternating forms packed only | same entries |

### Inventory by operand form

Counts use distinct XED iforms with ISA-set prefixes SSE, SSSE and AVX
and the F16C, FMA, GFNI, PCLMULQDQ and VPCLMULQDQ sets. They exclude
SSE4a, AES, AVX10 and forms whose only feature group is AVX10.
The state column includes MXCSR memory operands. MASKMOV with an
implicit address belongs in the memory column.

| XED ISA set group | Deterministic register profile | Conditional estimate | Memory | State |
| --- | ---: | ---: | ---: | ---: |
| SSE, SSSE | 282 | 4 | 290 | 5 |
| AVX except AVX512, F16C, FMA | 626 | 6 | 668 | 4 |
| AVX512 | 1,596 | 34 | 1,668 | 0 |
| GFNI, PCLMULQDQ, VPCLMULQDQ | 5 | 0 | 5 | 0 |
| Total | 2,509 | 44 | 2,631 | 9 |

A register entry maps a form to a mathematical family and its
parameters. These counts describe the inventory. They do not certify
each encoding or every exceptional result.

### Other families

| Domain | Register work outside the arithmetic table | Memory or state only, excluded |
| --- | --- | --- |
| SSE–SSE2 | MIN/MAX, CMP, COMI/UCOMI, CVT/CVTT, RCP/RSQRT, logic, moves, shuffles, packed integers | MXCSR loads/stores, fences, prefetch, streaming stores, MASKMOVDQU |
| SSE3–SSSE3 | Horizontal and alternating arithmetic, duplication, byte shuffle, align, integer multiply-add and signs | LDDQU, x87 FISTTP |
| SSE4.1–4.2 | Dot products, round, blend, widen/pack, insert/extract, tests, strings, CRC32 | MOVNTDQA |
| AVX, F16C, AVX2 | VEX forms, half conversion, 128-bit block and whole-vector permutations, broadcast, variable shifts | Memory broadcasts, gathers, mask loads/stores, VZEROUPPER/ALL |
| AVX512F, VL, BW, DQ, CD | Mask registers, comparisons, conversions, compress/expand, ternary logic, conflict, range, scale and reduce | Gathers, scatters, memory broadcasts and transfers |
| AVX512 extensions | IFMA, VBMI/2, BITALG, VNNI, VPOPCNTDQ, VP2INTERSECT, BF16, FP16 complex, ER estimates | PF prefetch, 4FMAPS and 4VNNIW require memory |

AES, SHA and AMX are separate projects. XOP, FMA4, SSE4a, AVX10 and MMX
execution are outside this Intel SSE/AVX profile. SSE forms with MM operands
use 64-bit images. Companion guides give the entries, proofs, checks
and limits for the remaining register families.

* [Transfers, bit selection, conflict and intersection](x86-register-transfers.md)
* [Carry-less products, GFNI and CRC32C](x86-polynomial.md)
* [Range, exponent, scale, reduction and fixup](x86-fp-transforms.md)
* [BF16 and complex FP16](x86-short-fp.md)
* [SSE4.2 packed strings](x86-packed-strings.md)
* [MM operands and additional VNNI signedness variants](x86-register-variants.md)
* [Reciprocal, inverse root and exponential estimates](x86-estimates.md)

For binary16/32/64, SCALEF agrees with IEEE scaling for every finite
exponent source and non-NaN first source. VPDPWUUDS follows the unsigned operation listing
where Intel's prose disagrees. Estimate enclosures require a relative
error premise for the delivered value.

## Arithmetic contract

Use `FP.ps .xmm` or `FP.pd .xmm` for directed binary32/64 arithmetic.
`FP.ph` selects binary16. The [datatype](x86-datatype.md) codec supplies
the same binary scalar carriers. Lane zero starts at bit zero. The sign bit
is at offset 31, 63 or 15 within the lane. `read_bits`, `read_pack` and
`pack_read` hold even for signaling NaNs.

* `p.arith op rc x y form mask old` uses x then y, or just y for square
  root. Scalar slots above slot zero copy x. In legacy SSE choose x equal
  to the old destination. VEX/EVEX can choose a distinct x. Bits beyond
  the image (legacy preservation, VEX/EVEX clearing) are unobserved.
* `p.fused op order rc d x y` uses d·y+x, x·d+y or x·y+d for 132,
  213 or 231 respectively. Scalar upper slots copy d. Signs change
  before rounding, leaving NaN signs alone. MADDSUB subtracts on even
  lanes and MSUBADD on odd lanes. There is a single IEEE delivery.
* `.all` is unmasked. `.merge k` retains old (d for FMA), and `.zero k`
  writes positive zero, when bit i of k is clear. A copied scalar upper
  slot ignores k. Inactive and copied lanes raise no flags.
* `.supplied mode` takes the caller's rounding direction. For x86 use
  nearest-even, down, up or toward zero. `.embedded mode` overrides
  the supplied direction and suppresses all exceptions. Use it only on
  supporting EVEX ZMM packed or XMM scalar register forms.
* [Std.Isa.x86SSE](../../../../Silmaril/Numeric/Ieee754/Std/Isa.lean)
  determines NaN payload choice, invalid results and signed zeros.
  FMA passes the ordered multiplicands and addend to that profile.
  This specifies an operand priority without asserting conformance of all
  processors on competing NaNs. Gradual underflow, tininess after rounding,
  DAZ and FTZ off, and non-trapping handling are assumed. The denormal
  operand status is outside the five IEEE flags.
* `flags i` gives new flags per lane. `raised_iff` characterizes their
  union. A caller can union `raised` with incoming sticky status.
  `read_run` and `flags_run` project any masked kernel, and `run_congr`
  allows arbitrary changes at ignored lanes. For unmasked arithmetic use
  `read_arith` and `flags_arith`. `ofOutcome_runOp` relates the scalar
  profile to canonical IEEE delivery off NaN results.

## Portable lane correspondence

Import [VecBridge.Thms](../../../../Silmaril/X86/Intrinsics/VecBridge/Thms.lean)
to connect the register operations to [Numeric.Vec](vec.md).
The arithmetic and integer definitions do not import this optional bridge.

* `run_observe` equates the entire output with `Vec.IEEE.masked`
  followed by `Packed.packVec` of the values and projection of the flags.
  This holds for any lane kernel, including x86 NaN propagation.
* `arith_portable` replaces the five scalar kernels by portable IEEE
  vector operations with the same rounding direction. It requires
  non-NaN delivery only on lanes that are evaluated. Canonical and
  x86 NaNs need not agree, even when the input operands are finite.
  Embedded rounding discards the portable flags. Upper scalar slots
  still copy x. The remaining inactive lanes merge old or become zero.
* `words_select` equates packed integer arithmetic with portable
  `zipWith`, `select` and `packVec` on every bit pattern.

Importing this header adds register projections to the opt-in
`devectorize` simp set. The [examples](../../../../Silmaril/X86/Intrinsics/VecBridge/Examples.lean)
scalarize a reindexed composition without asserting FMA equivalence.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.VecBridge.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.VecBridge.Examples
```

## Checks

```sh
lake build --wfail +Silmaril.X86.Intrinsics.FP.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.FP.Examples
```

## Comparison and classification

[Compare.Defs](../../../../Silmaril/X86/Intrinsics/Compare/Defs.lean) and
[Compare.Thms](../../../../Silmaril/X86/Intrinsics/Compare/Thms.lean)
extend the arithmetic table as follows. The same scalar upper-slot,
VL, feature and gradual-underflow assumptions apply.

| Register forms | Feature | Entry |
| --- | --- | --- |
| [V]MIN/MAX, [V]CMP × {PS,SS,PD,SD} | SSE single, SSE2 double, AVX, AVX512F | `minMax`, `cmp` (legacy/VEX), `cmpK` (EVEX) |
| [V]COMI/UCOMI × {SS,SD} | Same | `comi` on slot 0 |
| VFPCLASS × {PS,SS,PD,SD} | AVX512DQ | `classK` |
| EVEX half forms of the above | AVX512_FP16 | Same entries |

`extremum_second` proves bitwise selection of the second operand on
equality or unordered comparison. This includes opposite signed zeros and
an unchanged signaling NaN. Either NaN raises invalid. Compare predicates
follow the SDM CMPPD table, with bits 2–0 for legacy and 4–0 for VEX/EVEX.
Only signaling predicates raise invalid on a quiet NaN. A signaling NaN
raises invalid for either kind. SAE suppresses exceptions on supporting
EVEX forms.

True vector results fill the lane with ones. A k result has one bit per
slot, zero-extended by the caller if needed. `writeK_inactive` proves
that scalar upper slots and masked-off bits clear and raise no flags,
including under `.merge`. FPCLASS uses all eight immediate bits.
COMI/UCOMI return an optional order and IEEE flags. With exceptions masked,
the ZF/PF/CF triples for greater, less, equal and unordered are 000, 001,
100 and 111 respectively. No mutable EFLAGS state is included.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Compare.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Compare.Examples
```

## Packed integers, logic and k registers

[Words.Defs](../../../../Silmaril/X86/Intrinsics/Words/Defs.lean) and
[Words.Thms](../../../../Silmaril/X86/Intrinsics/Words/Thms.lean)
use `Words.ofWidth` with byte, word, dword or qword lanes.
`read` returns the [typed integer](../../../../Silmaril/Numeric/Integer.lean).
`write` takes an explicit old destination and mask, with projection and
active-lane congruence laws. These operations have no FP exceptions.

| Register family (V prefix where supported) | Entry and restrictions |
| --- | --- |
| PADD/PSUB, PADDS/PSUBS, PADDUS/PSUBUS | `arith` wrapping B/W/D/Q and saturating B/W |
| PMIN/PMAX, PAVG, PABS, PSIGN | Signedness for extrema, unsigned rounded-up B/W average, modular absolute value and negation |
| PMULL, PMULHW/HUW, PMULHRSW | Low product, signed/unsigned high half, rounded scaled signed word product (wraps) |
| AND/ANDN/OR/XOR PS/PD and PAND/PANDN/POR/PXOR | Bitwise on lane images, complement first operand for ANDN |
| PCMPEQ/PCMPGT, VPCMP, VPTESTM/NM | All-ones vector result via `arith`, k result via `cmp` (0 or 6 for EQ or GT) or `test` |
| MOVMSKPS/PD, PMOVMSKB, VPMOVx2M/M2x | `movMask` and `fromMask` |
| PSLL/PSRL/PSRA, variable shifts, VPROL/ROR, VPSHLD/SHRD | `shift` with imm8, low 64 bits of XMM, or per-element unsigned counts. Double shifts and rotations reduce modulo element width |
| VPTERNLOGD/Q, VPLZCNTD/Q, VPOPCNTB/W/D/Q | `ternlog` (destination is high selector bit), unary `arith` on second source |
| KADD, KAND/N, KOR, KXOR/XNOR, KNOT, KSHIFT, KUNPCK | `K.eval`, `K.shift`, `K.unpack`. Select width before the operation and zero-extend the result |
| KTEST, KORTEST, PTEST, VTESTPS/PD | `K.test` returns ZF, CF. For VTEST first extract both sign masks |

Baseline legacy packed integers use SSE2. PABS, PSIGN and PMULHRSW
require SSSE3. PMULLD, PCMPEQQ, PTEST and the additional B/W/D extrema
arrived in SSE4.1, PCMPGTQ in SSE4.2. Most VEX integer forms use AVX
at 128 bits and AVX2 at 256. Variable integer shifts require AVX2.
Check the opcode table for element widths and encoding-specific variants.

EVEX usually uses AVX512F for D/Q and BW for B/W, plus VL below 512
bits. Exceptions include DQ for PMULLQ, D/Q mask moves and floating
bitwise operations, CD for LZCNT, VBMI2 for double shifts, BITALG for
B/W popcount, VPOPCNTDQ for D/Q popcount. K word logic and ORTEST use F,
byte operations and word ADD/TEST use DQ, dword and qword use BW.
There is no implied instruction for every mathematical parameter tuple.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Words.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Words.Examples
```

## Integer products and distances

[Products.Defs](../../../../Silmaril/X86/Intrinsics/Products/Defs.lean)
and [Products.Thms](../../../../Silmaril/X86/Intrinsics/Products/Thms.lean)
group narrow lanes and apply the writemask to the wide result.
Use two `Words` witnesses on the same image.

| Register form | Entry | Elements and order |
| --- | --- | --- |
| PMULUDQ, PMULDQ | `mulEven` | Unsigned or signed even dwords to qword products |
| PMADDWD | `dot` | Signed word pairs to wrapping dword, zero accumulator |
| PMADDUBSW | `dot` | Unsigned x and signed y byte pairs to saturating signed word, zero accumulator |
| VPDPBUSD/S, VPDPWSSD/S | `dot` | Four unsigned × signed bytes or two signed × signed words. Add to signed dword destination, saturate only for S suffix |
| VPMADD52LUQ/HUQ | `madd52` | Add low or high 52 product bits to the full qword modulo 2⁶⁴ |
| PSADBW, MPSADBW, VDBPSADBW | `sad`, `multiSad`, `doubleSad` | Unsigned byte distances. MPSADBW slides the first source, DBPSADBW shuffles and slides the second |

PMULUDQ, PMADDWD and PSADBW use SSE2, PMADDUBSW SSSE3, PMULDQ
and MPSADBW SSE4.1. VEX XMM/YMM use AVX/AVX2. EVEX uses F for
dword multiplication and BW for word multiply-add and byte distances.
The accumulating forms require AVX512_VNNI or AVX512_IFMA (plus VL
for shorter vectors), or their respective AVX_VNNI and AVX_IFMA
VEX extensions. See the [additional VNNI variants](x86-register-variants.md).

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Products.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Products.Examples
```

## Selection and permutation

[Permute.Defs](../../../../Silmaril/X86/Intrinsics/Permute/Defs.lean)
uses `Words` even for FP shuffles. No arithmetic or NaN quieting occurs.
`shuffle op x y ctrl imm m old` treats x and y as ordered tables
and ctrl as a vector of selectors. For a one-table shuffle the data
is x. Immediate and variable selectors have separate operations.

| Register forms | Selector and scope |
| --- | --- |
| PSHUFB, PSHUFD/HW/LW, SHUFPS/PD, UNPCK and PUNPCK | `bytes`, `dwords`, `highWords`, `lowWords`, `shufPS/PD`, `unpackLo/Hi` within 128 bits |
| PALIGNR, PSLLDQ/PSRLDQ | `alignBytes` (y below x), `leftBytes`, `rightBytes` within 128 bits, zero past the end |
| MOVDDUP, MOVSLDUP, MOVSHDUP, broadcasts | `dupLow/High`, `broadcast`, `broadcastPair` on low source element(s) |
| BLENDPS/PD, PBLENDW/D, BLENDVPS/PD, PBLENDVB, [P]BLENDM | `blend`, `blendVariable` (sign bits), `blendK` |
| VPERMILPS/PD | `permilPS/PD` variable, `dwords` or `permilPDImm` immediate. PD variable uses bit 1 |
| VPERM2F128/I128, VSHUF{F,I}{32x4,64x2} | `perm2x128` with independent zero bits, `blocks` with one or two selector bits per block |
| VPERM{B,W,D,Q,PS,PD}, VPERMI2/T2, VALIGND/Q | `perm`, `permTwo`, `align` over the whole register. Immediate Q/PD uses `permQImm` within 256 bits |
| V[P]COMPRESS/EXPAND | `compress` masks source positions, `expand` masks destination positions |

For VPERMI2 take ctrl as old destination. For VPERMT2 take x as old
destination. Legacy SHUFPS and UNPCKPS use SSE, integer and PD
counterparts SSE2, duplicates SSE3, PSHUFB and PALIGNR SSSE3,
and blends SSE4.1. AVX adds VPERMIL and VPERM2F128. AVX2 adds
VPERM2I128 and whole-YMM D/PS and immediate Q/PD. EVEX forms use
AVX512F or BW by element width, with VBMI for whole-register byte
permutation and VBMI2 for byte/word compression and expansion.
Add VL for shorter packed forms. Use the SDM tables for the specific
broadcast source width and feature. See the [64-bit shuffles](x86-register-variants.md).

[Permute.Thms](../../../../Silmaril/X86/Intrinsics/Permute/Thms.lean)
proves lane selection, PSHUFB block confinement and the
`expand_compress` identity for both merging and zeroing.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Permute.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Permute.Examples
```

## Conversions

[Convert.Defs](../../../../Silmaril/X86/Intrinsics/Convert/Defs.lean)
uses separate source and destination witnesses. Packed conversions use the
low `min` of the two slot counts. When narrowing, choose the actual
destination width (at least 128 for an XMM result). The tail clears even
with merging. When widening, surplus source slots are ignored. Scalar
FP results copy `upper` above element zero. For legacy use the old XMM
as `upper`. For scalar GPR input or output use a single-slot `Words`
witness of the GPR width.

| Register forms | Entry |
| --- | --- |
| CVT between PS/PD or SS/SD, EVEX half forms, VCVT(PH2PS/PS2PH) including X variants | `fp` uses x86 NaN payload conversion |
| CVT from SI/USI, DQ/UDQ, QQ/UQQ, W/UW | `fromInt` with explicit signedness |
| CVT/CVTT to those integer formats | `toInt` or scalar `toInteger`. CVTT forces toward zero. Invalid returns signed minimum or unsigned maximum |
| ROUNDPS/PD/SS/SD | `integral`. Bit 3 suppresses precision only |
| PMOVSX/ZX and VPMOV, VPMOVS, VPMOVUS narrowing | `resize`. Signed or unsigned input, with optional saturation to the same signedness |
| PACKSSWB/DW, PACKUSWB/DW | `packSat`. Signed inputs, signed or unsigned saturation, x then y within each 128-bit block |

For VCVTPS2PH use `.supplied (Convert.direction imm supplied)` with
separate SAE where available. Bit 2 selects the supplied setting. Bits 1–0
otherwise select nearest-even, down, up or toward zero. Unlike ROUND,
bit 3 is ignored here. VCVTPS2PHX uses the ordinary rounding control.

SSE covers single/GPR and SSE2 double/GPR and packed DQ forms. ROUND,
PMOVSX/ZX and PACKUSDW require SSE4.1. VEX FP conversions use AVX,
and half/single forms require F16C. EVEX DQ integer conversions and
half/single conversions use AVX512F. Packed QQ conversions use DQ
except for half precision. SH/PH extensions use FP16. EVEX PACK
requires BW. Check the opcode table for VL and narrowing variants.
See the [PI](x86-register-variants.md) and [BF16](x86-short-fp.md) conversions.

[Convert.Thms](../../../../Silmaril/X86/Intrinsics/Convert/Thms.lean)
proves active-value and flag projection, inactive suppression, unconditional
tail clearing and block-local packing.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Convert.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Convert.Examples
```

## Horizontal arithmetic and reductions

[Horizontal.Defs](../../../../Silmaril/X86/Intrinsics/Horizontal/Defs.lean)
specifies the following legacy XMM and VEX register forms.

| Family | Features | Entry |
| --- | --- | --- |
| ADDSUBPS/PD, HADDPS/PD, HSUBPS/PD | SSE3, AVX XMM/YMM | `FP.addSub`, `FP.horizontal` |
| DPPS, DPPD | SSE4.1, AVX XMM, AVX YMM for DPPS only | `FP.dot` |
| PHADD/PHSUB W/D/SW | SSSE3, AVX XMM, AVX2 YMM | `Words.horizontal` |
| PHMINPOSUW | SSE4.1, AVX XMM | `Words.minPos` |

ADDSUB subtracts at even indices. Horizontal operations use adjacent
pairs, even minus odd for subtraction. Each 128-bit block places
results from the first source before results from the second.
SW saturates signed words. MINPOS selects the first minimum.

The dot-product high nibble gates the two or four products before
multiplication, substituting positive zero. DPPS adds products 0 and 1,
adds 2 and 3, then adds the sums. DPPD uses only the first pair.
Every arithmetic stage rounds separately. The low nibble gates delivery
of the block result. A zeroed output still observes the block's accumulated
flags. This reporting convention exposes the same union even when every
output bit is clear. NaNs follow the scalar profile in this tree order.
Intel leaves horizontal NaN selection implementation-dependent.

[Horizontal.Thms](../../../../Silmaril/X86/Intrinsics/Horizontal/Thms.lean)
proves pair confinement, projection and flag accumulation. Neither a
sequential sum nor an FMA chain is substituted for the specified reduction.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Horizontal.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Horizontal.Examples
```

### Scalar reduction sequences

[Reduction.Defs](../../../../Silmaril/X86/Intrinsics/Reduction/Defs.lean)
models the 124 `reduce_*` sequences in the
[Intel Intrinsics Guide 3.6.9](https://www.intel.com/content/dam/develop/public/us/en/include/intrinsics-guide/data-latest.xml)
(SHA-256 `6762a50652a35ef663fd532ed83b789d19bbc2ac7e94b1771f19d666d96c2c30`).
The iform count excludes these multi-instruction sequences.

| Elements | Width and Guide prerequisite | Operations |
| --- | --- | --- |
| epi8/16, epu8/16 | XMM/YMM, AVX512BW + VL | `words` add, mul, and, or, signed/unsigned min/max |
| epi32/64, epu32/64 | ZMM, AVX512F | Same |
| PS/PD | ZMM, AVX512F | `fp` add, mul, min, max |
| PH | AVX512_FP16, add VL for XMM/YMM | Same, unmasked |

Each stage pairs corresponding slots of the low and high halves using
`Vec.gather` and `zipWith`. The low half comes first. For four inputs
the order is (0 op 2) op (1 op 3). Integer arithmetic wraps. FP rounds
at each node, uses x86 second-operand extrema and accumulates flags.
This specifies the Guide's tree and a scalar flag profile. Compiler
implementations can differ, especially on rounding order and NaNs.

An inactive leaf contributes the operation's fill regardless of mask
mode. Add and OR use zero, multiply uses one and AND uses all ones.
Minimum uses the largest value and maximum the smallest. For PS/PD
these are **finite** extrema in the pinned operation listings. This
choice matters for infinities and empty masks. Integer min/max choose
the extrema of the indicated signedness.

[Reduction.Thms](../../../../Silmaril/X86/Intrinsics/Reduction/Thms.lean)
projects each stage, proves the slot counts are powers of two and
shows that changing inactive inputs preserves the scalar and its flags.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Reduction.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Reduction.Examples
```
