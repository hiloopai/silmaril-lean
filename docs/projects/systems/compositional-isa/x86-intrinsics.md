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
execution are outside this Intel SSE/AVX profile. Exact division or square root
does not specify a processor's reciprocal estimates. Numerical enclosures
belong to [Approx.Ball](../../../../Silmaril/Numeric/Approx/Ball/Binary/Thms.lean).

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
