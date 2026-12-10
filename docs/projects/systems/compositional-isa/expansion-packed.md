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

## Linear sum, scale and compression

[Packed.Linear.Defs](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Linear/Defs.lean)
and [Packed.Linear.Thms](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Linear/Thms.lean)
specialize the [linear schedules](expansion-linear.md) in
`Silmaril.Numeric.Expansion.Integration.Packed.Linear`.
They follow [Shewchuk (1997)](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf),
Theorems 13, 19 and 23 and Corollary 22. All three schedules eliminate zeros.
The ordered, disjoint input bands must have positive width and nonzero
values. Strong nonoverlap allows isolated touching pairs of one-bit words.
Nonadjacency requires a vacant bit between every pair.

| Entry point | Input requirement | Output shape on success | Length bound |
| --- | --- | --- | --- |
| `fastSum? xs ys` | Both lists strong | Strong, checked after the pass | $m+n$ |
| `scale? k xs a`, `scaleFused? k xs a` | Level $k$, finite scalar | Level $k$, checked after the pass | $2m$ |
| `compress? xs` | Normal | Nonadjacent, proved from the input | $m$ |

Here $m$ and $n$ are input lengths. Each `*_spec` proves the exact value,
length bound and stated shape. `sign_eq` applies to all three levels.
An invalid list, failed intermediate round, failed order check or failed
shape check gives `none`. In particular, compression can overflow even on
normal input. The scalar check also applies to the empty list.

### Local laws and compression

Use `fast? x y` for a standalone FastTwoSum. It checks the unsigned
magnitude indices, both inputs and the rounded head.
`call_eq_fast` proves equivalence to the generic ordered call.
`fastCore?` is the finite-only callback and requires $|y|\le |x|$.
The generic fast sum and scale test order using the observed magnitudes.
The stable merge and zero elimination also use exact observations.
No transform is accepted by testing a rational reconstruction equation.

`fastExact` follows from packed nearest-even FastTwoSum. Ordered
recovery makes the virtual addend finite, so TwoSum gives the same
head and numerical residual. This transfers the input lattice bounds.
For `rounded_gap`, compare the scaled floor and ceiling of the exact
magnitude. Away from a tie the error is strictly less than half a step.
At a midpoint the chosen coefficient is even, so the head is a multiple
of **twice** the step. In either case a nonzero residual ends strictly
below the lowest occupied head bit. Relative roundoff also bounds its
magnitude by half the large operand. These facts give `fastGaps`.
`tightHigh` follows from the minimal upper endpoint.

`compressRaw_nonadjacent` uses these local laws for **every** successful
raw compression of a normal input. The public compressor runs one input
validation and two passes with the finite-only callback. It omits the
magnitude tests on both passes and the output scan. `compress_eq_checked`
proves equality to the generic checked compressor, including rejection
and returned bits.

### When raw sum and scale need no output check

`fastSumRaw_normal` and `scaleRaw_normal` use disjoint incoming bands.
For sum, inspect the merged stream after its first word. For scale,
consider the low/high stream of the products, ignoring zeros. Replace
`bands` by `spaced` in the disjointness premise to require one further
vacant bit. The corresponding `*_nonadjacent` theorems then derive
strict gaps on the raw outputs.

For scale, `ScaleSpaced xs a` is a sufficient **input-only** condition.
Write $L,H$ for the occupied endpoints. For each earlier word $x$ and
later word $y$, require

$$
H(x)+H(a)+1 < L(y)+L(a).
$$

Both parts of a product inherit its lower lattice. Nearest rounding
bounds either magnitude by twice the exact product magnitude, allowing
one carry bit at the upper end. The two parts themselves have a gap by
`rounded_gap`. Thus `scaleRaw_spaced` and `scaleFusedRaw_spaced` prove
nonadjacency without a stream or output test. This includes every
successful singleton scale. The condition is sufficient, and the
general checked APIs do not require it.

The [kernel examples](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Linear/Tests.lean)
adapt Figure 10 to precision 53. Merging $[1/2,2^{54}-2]$ with
$[1/2,2^{54}-2,2^{56}]$ leaves $[-1,-2,3\cdot 2^{55}]$. The two
nonadjacent inputs give a strong result with touching low words.
Compression produces $[-3,3\cdot 2^{55}]$ with a proved gap. A separate
scale example reaches four output words from two inputs outside the
spacing criterion. General preservation of strong shape by raw fast sum
and of the input level by raw scale remains outside these proofs.

## Verification

```bash
lake build --wfail +Silmaril.Numeric.Expansion.Integration.Packed.Tests \
  +Silmaril.Numeric.Expansion.Integration.Packed.Linear.Tests
for m in Silmaril.Numeric.Expansion.Integration.Packed.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Integration.Packed.{Transforms,Bands,Separation,Fused} \
         Silmaril.Numeric.Expansion.Integration.Packed.Linear.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.{Gap,Transforms,Scale,Shape}; do
  lake env leanchecker "$m" || exit 1
done
```

## References

- [IEEE 754-2019](https://doi.org/10.1109/IEEESTD.2019.8766229), §§3.4, 4.3.1 and 5.4.1.
- T. J. Dekker, [*A floating-point technique for extending the available precision*](https://doi.org/10.1007/BF01397083), 1971.
- T. Ogita, S. M. Rump and S. Oishi, [*Accurate Sum and Dot Product*](https://doi.org/10.1137/030601818), §3, 2005.
- J. R. Shewchuk, [*Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric Predicates*](https://www.cs.cmu.edu/~quake/robust.html), §2, 1997.
