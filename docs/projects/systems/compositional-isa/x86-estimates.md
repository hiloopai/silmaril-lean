# Reciprocal, inverse square root and exponential estimates

Use the [register profile and pinned Intel SDM](x86-intrinsics.md).
[Estimate.Defs](../../../../Silmaril/X86/Intrinsics/Estimate/Defs.lean)
separates forced encodings from a caller-supplied function on ordinary
inputs. No processor lookup table is assumed.

| Register forms | Feature and width | Accuracy after delivery |
| --- | --- | --- |
| [V]RCP/RSQRT PS, SS | SSE or AVX XMM, AVX YMM packed | legacy, ≤ 3/8192 |
| VRCP14/VRSQRT14 PS, PD, SS, SD | AVX512F, add VL for shorter packed forms | < 2⁻¹⁴ |
| VRCP28/VRSQRT28 PS, PD, SS, SD | AVX512ER ZMM packed or XMM scalar | < 2⁻²³ single, < 2⁻²⁸ double |
| VRCP/VRSQRT PH, SH | AVX512_FP16, add VL for shorter packed forms | < 2⁻¹¹ + 2⁻¹⁴ |
| VEXP2 PS, PD | AVX512ER ZMM | < 2⁻²³ |

## Exceptional inputs and delivery

Use `run p op candidate upper x old form mask sae`. The scalar upper
slots copy upper, which is the old destination for legacy SSE.
Only ER supports SAE here. Rounding control does not select the estimate.
The model follows the descriptions and special-value tables in SDM
chapters 4, 5 and 8.

* Legacy and ER flush subnormal inputs to signed zero and tiny outputs
  to signed zero. The candidate decides the implementation-dependent
  legacy RCP transition to zero. For 14-bit and half forms the optional
  DAZ and FTZ settings are off.
* Signed zeros, infinities, NaNs, negative root arguments and the
  specified reciprocal thresholds are handled before estimation.
  Non-legacy inverse powers of two and inverse roots of powers of four
  use exact scaling where the threshold and flushing rules permit it.
  EXP2 handles integral arguments, overflow and flushing.
* Legacy, 14-bit and half estimates raise no flags. ER can signal
  invalid, divide by zero or overflow. For negative RSQRT28 the
  Description explicitly requires invalid, including for negative
  infinity. A negative subnormal acts as negative zero instead.
  The candidate must itself obey the ordinary range and sign requirements.
  The function accepts arbitrary candidates without checking these.

## Accuracy

[Estimate.Accuracy](../../../../Silmaril/X86/Intrinsics/Estimate/Accuracy.lean)
uses the existing exact format views and real balls.
`admissible` requires finite input and output and the indicated relative
error bound with respect to the mathematical target. Apply this contract
to ordinary, in-range inputs only. Small or flushed outputs can fall
outside the bound. It is a proposition about the **finished** encoding.

[Estimate.Thms](../../../../Silmaril/X86/Intrinsics/Estimate/Thms.lean)
proves that the exact target lies in a closed ball centered on the observed
estimate z with radius ε |z| / (1 − ε). The packed theorem needs an accuracy
premise only for the active lane being projected. Forced results are
independent of the estimator. The executable `inverseCandidate` uses
nearest-even division or one rounded square root of an exact reciprocal.
No universal accuracy or hardware identity is asserted for this candidate.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.Estimate.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.Estimate.Examples
```

## Executable accuracy certificates

[EstimateCheck.Defs](../../../../Silmaril/X86/Intrinsics/EstimateCheck/Defs.lean)
adds `representative op` for all three targets. Use it as the candidate
argument of `eval` or `run`. For a non-integral EXP2 input, write it as
its floor plus a fraction. Multiply the successive binary64 square
roots of two corresponding to the set bits among the first 32
fractional places. Scale by the integral power of two and convert.
This is one executable choice, with no claim about processor bits.

`check op x z` tests a finished estimate z from **any** candidate.
[EstimateCheck.Thms](../../../../Silmaril/X86/Intrinsics/EstimateCheck/Thms.lean)
proves that a successful check establishes `admissible` and hence
the enclosure. Use `check_sound` with `active_enclosure` on a selected
slot. Only rational comparisons and integer powers enter the check.

* For reciprocal, compare directly against the exact rational.
* For inverse root, require x > 0 and z ≥ 0, then bound z² x
  between (1 − ε)² and (1 + ε)².
* For EXP2 write x = m/n in lowest terms. Require z ≥ 0 and bound
  zⁿ between (1 − ε)ⁿ 2ᵐ and (1 + ε)ⁿ 2ᵐ.
  The checker declines n > 32 or |m| > 32768 to limit integer size.

Every test uses strict bounds, including for the legacy inclusive
tolerance. False means uncertified. A successful check certifies the
real error, without checking exceptional delivery, flags or opcode
legality. There is no proof that the representative always passes.

```sh
lake build --wfail +Silmaril.X86.Intrinsics.EstimateCheck.Examples
lake env leanchecker --fresh Silmaril.X86.Intrinsics.EstimateCheck.Examples
```
