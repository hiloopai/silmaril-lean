# Binary64 expansions

[Packed.Defs](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Defs.lean)
supplies `ops : Ops Binary64` and `bands : Bands Binary64` in
`Silmaril.Numeric.Expansion.Integration.Packed`.
[Packed.Thms](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Thms.lean)
instantiates the [finite expansion algorithms](expansion.md). Components are
ordered from least to most significant. The empty list represents exact zero.
A rejected operation returns `none`, which conveys no sign information.

## Input and rounding contracts

The value and finiteness definitions coincide with `Expansion.Filter.value`
and `Expansion.Filter.Finite`. Each finite word denotes its exact signed
rational value. The total value function assigns zero to nonfinite words.
Use `normalize?` for untrusted lists, or establish finiteness before calling
the generic routines. Their empty and singleton cases can skip pair checks.
`normalize_spec` certifies finite inputs, a normal result and preservation of
the sum. Every word of a normal list is finite by `normal_finite`.

| Operation | Acceptance and computation |
| --- | --- |
| `ops.twoSum x y` | Both inputs, the rounded sum and the rounded virtual addend `(x + y) - x` must be finite. Use [unordered TwoSum](eft-add.md). |
| `ops.twoProduct x y` | Both inputs must be finite. Either signed zero gives two positive zeros. Otherwise use [Dekker TwoProd](eft-product.md) when each biased exponent is in [1, 2017] and their sum is in [1076, 3067]. |

`sum_accept_iff` and `product_accept_iff` characterize acceptance exactly.
These are field checks. There is no evaluation of the transform identities,
bit separation or list normality in either acceptance test. The underlying
packed IEEE model implements separate nearest-even rounds with gradual
underflow. The generic list routines still use exact observations for zero
elimination and the estimate radius. No claim is made about native instruction
selection, exception flags, zero signs or performance.

The Dekker product window is sufficient and conservative. It excludes nonzero
subnormal operands and some exact products, including the largest finite
word times one. A subnormal residual is allowed. The default backend never contracts operations or switches algorithms. Addition can reject a finite head if the virtual addend overflows.

## Proofs

- `sum_spec` and `product_spec` connect the guards to the packed transform
  theorems. `sumExact` and `productExact` reconstruct the exact input
  operation. `val_zero`, `isZero_iff` and `val_neg` support numerical zero
  elimination and signed differences.
- For a nonzero word strip all factors of two from the significand, giving
  magnitude $m 2^k$ with $m$ odd. The interval is
  $[k, k + \lfloor\log_2 m\rfloor + 1)$. `fits` supplies the lower quantum
  and an upper bound with room for that quantum. `multiple_iff` and
  `high_le_iff` characterize both endpoints exactly.
- Compare the rounded magnitude with the representable coefficients one
  step above and below it, allowing a carry at the upper endpoint and
  treating zero separately. Nearest rounding makes the error strictly
  smaller than this step. If the step is finer than a lattice containing
  the exact input, the error is an integer multiple of the step and must
  vanish. This proves `rounded_multiple` for any binary grid format.
- Both parts of a sum therefore inherit a common input lattice. A nonzero
  tail implies a nonzero head by the relative roundoff bound. The tail fits
  below the lowest occupied head bit. Comparing the nearest head with
  each input bounds the tail by **both** input magnitudes. Together these
  prove `sumSeparated` for every accepted addition, in either order.

`grow_spec` and `sum_list_spec` require a normal initial expansion.
`scale_spec`, `product_list_spec` and `compress_spec` produce normal lists
without an input ordering premise. All give exact values on success.
`leading_sign` gives both strict signs and detects exact cancellation by
emptiness. For a normal list, `sign_eq` proves that `sign` reads the exact
three-way comparison using only emptiness and the leading sign bit.
For the low-to-high estimate $(q,r)$, `estimate_error` gives

$$
|\mathrm{value}(xs)-\mathrm{val}(q)|\le r\le
((1+2^{-53})^{\max(0,|xs|-1)}-1)\sum_{x\in xs}|\mathrm{val}(x)|.
$$

There is no additive underflow term for a rounded sum of two grid values.
A predicate can reuse these laws after its own input validation and fall
back on rejection. Predicate correctness is outside this backend.

## Optional fused multiplication

Select `fusedOps` explicitly to replace only the product transform. It
computes a rounded head and a [fused correction](eft-fused.md) with one
rounding. Inputs and the head must be finite. Either zero bypasses the
alignment test. Otherwise the sum of the lowest occupied bit positions
must be at least $-1074$. This accepts aligned subnormal products and
needs no splitter headroom.

The product of two odd signed coefficients is odd. Hence
`product_multiple_iff` proves the bit test equivalent to alignment on
the least subnormal lattice. `fused_eq_checked` proves agreement on
rejection and output bits with the fused transform guarded by the
correction's inexact flag. The bit test itself reads no flags.
`fused_productExact` proves reconstruction. `fused_product_list_spec`
returns normality and value in terms of the default `ops`, so the same
sign reader applies. Intermediate additions can still reject.

## Verification

```bash
lake build --wfail +Silmaril.Numeric.Expansion.Integration.Packed.Tests
for m in Silmaril.Numeric.Expansion.Integration.Packed.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Integration.Packed.{Transforms,Bands,Separation,Fused}; do
  lake env leanchecker "$m" || exit 1
done
```

## References

- [IEEE 754-2019](https://doi.org/10.1109/IEEESTD.2019.8766229), §§3.4, 4.3.1 and 5.4.1.
- T. J. Dekker, [*A floating-point technique for extending the available precision*](https://doi.org/10.1007/BF01397083), 1971.
- T. Ogita, S. M. Rump and S. Oishi, [*Accurate Sum and Dot Product*](https://doi.org/10.1137/030601818), §3, 2005.
- J. R. Shewchuk, [*Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric Predicates*](https://www.cs.cmu.edu/~quake/robust.html), §2, 1997.
