# Packed string comparisons

The [pinned Intel reference](x86-intrinsics.md), volume 2B §4.1 and
Tables 4-1 through 4-7, defines PCMPESTRI/M and PCMPISTRI/M (SSE4.2)
and the V-prefixed forms (AVX). All take 128-bit images.

[Strings.compare](../../../../Silmaril/X86/Intrinsics/Strings/Defs.lean)
takes the immediate and two images. Implicit lengths stop at the first
zero element. For explicit lengths supply the signed accumulator and
data-register readings at the chosen 32- or 64-bit width. Their absolute
values are capped at the lane count. An embedded zero is then ordinary
data. An unmatched index is 16 for bytes or 8 for words.

| Immediate bits | Selection |
| --- | --- |
| 0, 1 | Words instead of bytes, signed instead of unsigned |
| 3–2 | Equal any, inclusive endpoint pairs, equal each, equal ordered |
| 5–4 | Positive, negative, masked positive, masked negative |
| 6 | High instead of low index, expanded instead of compact mask |
| 7 | Ignored |

I forms use `index`. M forms use `mask`. CF reports a nonempty result,
ZF a short second input, SF a short first input, OF the low result bit.
AF and PF clear. No GPR, EFLAGS or XMM state is read or updated.
Ordered comparisons near the end test only the prefix that fits.
[Strings.Thms](../../../../Silmaril/X86/Intrinsics/Strings/Thms.lean)
proves length sign invariance, bit projection and the masked polarity
rules for invalid positions. In particular, two invalid positions remain
equal under masked negative equal-each comparison.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Strings.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Strings.Examples
```
