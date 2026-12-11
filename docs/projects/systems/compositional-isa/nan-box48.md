# Storing 48-bit words in binary64

[NaNBox48][defs] reserves one quiet-NaN prefix in the [Binary64 carrier][binary].
The layout from bit 63 to bit 0 is `0 | 11111111111 | 1 | 001 | word[47:0]`.
Only the high 16 bits `0x7ff9` are accepted. This tag is a local storage
convention. The sign, exponent and quiet bit follow the [interchange model][std]
([IEEE 754-2019][ieee] §§3.4, 6.2.1). The word has no implied signedness,
address interpretation or pointer provenance.

## Contract

[Theorems][thms] recover the exact high and low slices, all three IEEE fields,
the quiet class and the datum `.nan false` for every word, including zero.
`decode_encode` and `encode_injective` give lossless storage.
`decode_eq_some_iff` also proves the reverse direction for accepted inputs.
Any other prefix yields `none`, including on all finite values, infinities,
signaling NaNs and the positive canonical quiet NaN. A foreign quiet NaN with
the reserved prefix **is accepted**. A mixed numeric/word store must exclude
that prefix from its numeric inputs or canonicalize numeric NaNs before storage.

Raw bit copies and `Binary64.equivF64` preserve the word. The decoded datum
discards the payload. Floating-point arithmetic and format conversions may
canonicalize NaNs or change payload bits. In this model even adding zero
produces `0x7ff8000000000000`. `decode_add_zero` proves rejection for every
word. The [NaN policies][policies] explain the
choice. The codec proves no hardware behavior or general IEEE conformance.

## RISC-V register boxing

The [D extension §21.1.2][rv] requires all upper bits to be ones for a narrow
FP operand in a wider register. In [LPS][lps], `nanBox` writes 32 ones above
the binary32 lane and `unboxS` substitutes the canonical binary32 NaN on
a malformed operand. Such valid registers have prefix `0xffff` and are all
rejected by `decode_high_ones`. The 48-bit codec neither interprets a narrow FP lane nor
substitutes a floating-point value on failure.

## Verification

Run the [kernel examples][examples] and their proof dependencies.

```sh
lake build --wfail +Silmaril.Numeric.Ieee754.NaNBox48.Examples
```

They cover zero and maximal words, a high payload bit, the legacy carrier
round trip, rejected classes and prefixes, an RV boxed single and tag loss
on addition. No platform FP operation is needed.

[defs]: ../../../../Silmaril/Numeric/Ieee754/NaNBox48/Defs.lean
[thms]: ../../../../Silmaril/Numeric/Ieee754/NaNBox48/Thms.lean
[examples]: ../../../../Silmaril/Numeric/Ieee754/NaNBox48/Examples.lean
[binary]: floating-point.md
[std]: ../../../../Silmaril/Numeric/Ieee754/Std/Encoding.lean
[policies]: ../../../Ieee754Std.md
[ieee]: https://standards.ieee.org/ieee/754/6210/
[rv]: https://docs.riscv.org/reference/isa/v20260120/unpriv/d-st-ext.html#nanboxing
[lps]: ../../../../Silmaril/RiscV/LPS/Sem.lean
