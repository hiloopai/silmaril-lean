# AMX tile values

`Silmaril.X86.Intrinsics.AMX` models successful, completed operations on
values. See Intel vol. 2 §1.10 (AMX-E1 through E6) and the instruction
entries below. No memory, exceptions, instruction encodings, control registers,
availability tests or performance model are involved.

## Shapes and transfers

[Tile](../../../../Silmaril/X86/Intrinsics/AMX/Tile.lean) uses a palette-1
bank of eight names, each with sixteen 512-bit rows. A shape is either
disabled (both dimensions zero) or has 1–16 rows and 1–64 bytes per row.
A configured `State` carries a proof of validity. The data may initially
contain arbitrary bits outside the shapes, so the frame and zeroing laws
also apply to dirty padding. Index zero is the low end of each row.

| Intel name | Value operation |
| --- | --- |
| LDTILECFG | `ldtilecfg` accepts a typed configuration, rejects invalid shapes and clears all data. `none` selects palette zero. |
| STTILECFG | `sttilecfg` projects the configuration including the restart row. |
| TILERELEASE | `tilerelease` is the released bank, with no observable tile data. |
| TILEZERO | `tilezero` clears a whole enabled tile. |
| TILELOADD, TILELOADDT1 | `tileloadd` preserves rows below the restart row, copies the active suffix and zeros its padding and upper rows. |
| TILESTORED | `tilestored` exposes only the active suffix as a partial byte family. |

AMX-E3 transfers require `start < rows` and `colsb % 4 = 0`.
`transfer_guard` and `canTransfer_iff` give the exact acceptance condition
for both directions. A 1×3-byte tile can be configured and zeroed but
cannot be loaded or stored. Successful transfers, zeroing and dots
reset `start`. Other tiles retain every bit. Reserved config bytes, addresses,
strides, ordering of overlapping stores, faults and cache hints are outside
the typed interface.

## Dots

`compatible` requires distinct enabled names D, A, B, dword-aligned widths,
equal D/A row counts, equal D/B byte widths, and A's dword width equal to
B's row count. `Profile` limits K in groups and N in bytes. `dot_success`
characterizes acceptance. `dot_word` gives the active result and zero fringe.
`dot_frame` covers the rest of the bank. For output (r,j), group i pairs
dword i of A row r with dword j of B row i. B packs consecutive reduction
terms *vertically* into each dword.

* TDPBSSD, TDPBSUD, TDPBUSD, TDPBUUD select signed/signed, signed/unsigned,
  unsigned/signed and unsigned/unsigned byte interpretations of A/B.
  `intCell_sum` proves equivalence to adding the integer sum of all four
  products per group modulo 2³².
* TDPBF16PS places each BF16 payload in the upper half of a single.
  FP32 input flushing therefore treats BF16 subnormals as signed zeros.
* TDPFP16PS first widens binary16 **without** input flushing. Even the
  smallest FP16 subnormal becomes a normal FP32 number.

`floatCell_chains` proves the paired fold equals two independent ordered
FMA chains starting at +0, one per halfword. The chains are added, then
added to D. All FP32 operations use nearest-even, DAZ and FTZ with
after-rounding tininess through the library's
[fixed profile](../../../../Silmaril/Numeric/Float/Instances.lean).
No MXCSR input or flag output is exposed. The cancellation example sums
4096² and −4096² in one chain and 1 in the other, yielding 1.

The tile entries specify the accumulation order and flushing but do not
settle every NaN payload tie. This reference quiets the first NaN (A, B,
accumulator for FMA, left then right for addition), preserves its sign and
uses negative indefinite for invalid operations without a NaN operand.
Hardware payload agreement is unproved. No error bound or equivalence to
an unrounded real dot is assumed.

The scope is AMX-TILE, INT8, BF16 and FP16 in the pinned instruction index.
Other palettes and optional AMX-COMPLEX, FP8, TF32, TRANSPOSE, AVX512,
MOVRS and other extensions outside these entries are unsupported.

## Reference and checks

[Intel SDM 325462-090US, February 2026, vol. 2](https://cdrdv2-public.intel.com/874240/325462-090-sdm-vol-1-2abcd-3abcd-4.pdf)
(SHA-256 `3686e42931e893b5016c70fb131403795ef173237d073afcfec52755fcd3ea50`).

[Definitions](../../../../Silmaril/X86/Intrinsics/AMX/Defs.lean) ·
[Theorems](../../../../Silmaril/X86/Intrinsics/AMX/Thms.lean) ·
[Executable checks](../../../../Silmaril/X86/Intrinsics/AMX/Examples.lean)

```sh
lake build --wfail +Silmaril.X86.Intrinsics.AMX.Examples
lake env leanchecker Silmaril.X86.Intrinsics.AMX
lake env leanchecker Silmaril.Proofs.X86.Intrinsics.AMX
```
