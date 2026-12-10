# Checked fused products

[Definitions](../../../../Silmaril/Numeric/EFT/Product/Fused/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/EFT/Product/Fused/Thms.lean) ·
[Proofs](../../../../Silmaril/Proofs/Numeric/EFT/Product/Fused) ·
[Kernel tests](../../../../Silmaril/Numeric/EFT/Product/Fused/Tests.lean)

`Silmaril.Numeric.EFT.Product.Fused.checked?` returns an exact two-word
product or `none` for any [packed interchange format](floating-point.md).
It uses the [EFT addition](eft-add.md) pair and signed value interpretation.
`twoProd` returns the raw pair without the guard. In binary64 its two
encodings agree with [`Product.twoProdFma`](eft-product.md).

## Guard

1. Compute $h=\operatorname{RN}(a b)$. Reject an all-ones exponent in $h$.
2. Compute `Binary.fmaWith .nearestTiesToEven a b (-h)`. Reject if **this
   operation's** `inexact` flag is set.
3. Return $h$ and the FMA value.

The guard reads a packed field and a flag. It makes no rational reference
calculation or comparison. The underlying executable IEEE operations
themselves use the library's exact semantics. Rounding is nearest, ties to
even, with gradual underflow. Negation toggles the sign bit. The FMA rounds
the exact product minus the high word once.

The multiply may be inexact. Accumulated sticky flags from both operations
would incorrectly reject recoverable products. Conversely, the FMA can have
clear flags with an infinite high word. Both guard steps matter.

## What acceptance means

`checked?_iff` is unconditional. Acceptance returns exactly the raw pair,
implies both inputs are finite and proves `Add.Sum.Exact` for their product.
Conversely, if the raw pair satisfies that contract for the finite inputs,
the guard returns it. Both zero signs denote zero in the numeric statements.

Write $x,y$ for the signed input values, $q=xy$, and $H$ for the finite
rounded high value. The following are equivalent.

- The guard accepts.
- The FMA's inexact flag is clear. In this case all five FMA flags are clear.
- The low word has value $q-H$.
- $q$ is an integer multiple of the least subnormal $2^{\mathrm{qmin}}$.
- Some two finite words of the format sum exactly to $q$.

See `flag_iff`, `flags_empty_iff`, `checked?_aligned_iff` and
`checked?_possible_iff`. The last equivalence requires a finite high word.
An overflowing product might still be the sum of two other finite words.

## Why one correction word suffices

For precision $p$, [`Precision.product_rep`](rounding-precision.md) puts
$|q|$ on a proof grid with $2p$ coefficient bits. If $q$ is aligned, take
$2^e$ to be the coarser of this coefficient's quantum and the least
subnormal. Up to $2^p 2^e$ the product already fits. Above that point
the high word is also aligned at $2^e$, and the normal relative error
bound gives $|q-H|\le |q|2^{-p}\le 2^p 2^e$. Thus the difference fits
on the original grid. The same error bound implies $|q-H|\le |H|$.
This proves the correction is in range even if $|q|$ exceeds the largest
finite value. Conversely, adding two finite words preserves alignment.

The proof uses the actual packed FMA delivery specification. For a finite
high word the inputs must be finite, so the FMA has a numerical exact
outcome. Its inexact flag records overflow or a change in magnitude.
The delivered sign gives the signed residual when the flag is clear.
The result assumes the library's per-operation flags and explicit FMA.
It makes no claim about compiler transformations, flush-to-zero modes,
hardware flag access or other rounding directions.

## Binary16 boundaries

| Inputs | Decision | Reason |
| --- | --- | --- |
| $251\times261$ | Return $(65504,7)$ | $65511$ exceeds the largest finite value but rounds to it |
| $252\times260$ | Reject | $65520$ is the overflow midpoint |
| Largest subnormal times $1023$ | Accept | The correction is the least subnormal |
| Least subnormal times $1/2$ | Reject | No two finite words sum to $2^{-25}$ |
| $(1+2^{-10})2^{-5}$ times $1+2^{-10}$ | Reject | The high word is normal but the correction is $2^{-25}$ |

## References and checks

- T. Ogita, S. M. Rump and S. Oishi, [*Accurate Sum and Dot Product*](https://doi.org/10.1137/030601818),
  SIAM Journal on Scientific Computing **26** (2005), Algorithm 3.5.
- [IEEE 754-2019](https://doi.org/10.1109/IEEESTD.2019.8766229),
  §§3.4, 4.3.1, 5.4.1 and 7.4–7.6 for interchange, rounding, FMA and exceptions.

```bash
lake build --wfail +Silmaril.Numeric.EFT.Product.Fused.Tests
for m in Silmaril.Numeric.EFT.Product.Fused.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.EFT.Product.Fused.{Lattice,Packed,Guard}; do
  lake env leanchecker "$m" || exit 1
done
```
