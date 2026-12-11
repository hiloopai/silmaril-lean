# Binary64 expansions

[Packed.Defs](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Defs.lean)
supplies `ops : Ops Binary64` and `bands : Bands Binary64` in
`Silmaril.Numeric.Expansion.Integration.Packed`.
[Packed.Thms](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Thms.lean)
instantiates the [finite expansion algorithms](expansion.md). Components are
ordered from least to most significant. The empty list represents exact zero.
A rejected operation returns `none`, which conveys no sign information.

For repeated operations, [Packed.Linear.Compose](#chaining-without-shape-scans)
maintains a vacant bit between words without intermediate shape scans.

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
word times one. A subnormal residual is allowed. The default backend
never contracts operations or switches algorithms. Addition can reject a
finite head if the virtual addend overflows.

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
The [packed orientation](expansion-orient2d.md#packed-binary64)
and [geometry](expansion-geometry.md#binary64-products-and-leading-sign)
consumers prove their predicate contracts and handle range failures.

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
The schedules follow [Shewchuk (1997)](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf),
Theorems 13, 19 and 23. All three eliminate zeros. The strong
preservation claims in Theorem 13 and Corollary 22 have exceptions
[described below](#when-raw-sum-and-scale-need-no-output-check).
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

For [fast sum](expansion-fast-sum.md), two strong inputs give a normal
raw result. Its leading word already gives the exact sign. A strict gap
follows if each input word has occupied width at most 52 bits, or if
the merged stream satisfies the 52-bit prefix budget. With full-width
words, two nonadjacent inputs can yield $[-1,-6]$, which is normal
but fails the strong filter. This is distinct from
[Figure 10 at precision 53](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Linear/Tests.lean),
whose touching one-bit words $-1,-2$ still pass that filter.

For [scale](expansion-linear-scale.md), normal input proves FastTwoSum
order and normal output. Nonadjacent input gives nonadjacent output
regardless of scalar width. So does normal input with scalar width at
most 52 bits. `Expansion.Linear.Scale.dekker?` and `fused?` check
normal input and a finite scalar once, then omit order and output
checks. They agree with the corresponding `Packed.Linear` scale at
level `.normal`, including failure. Strong input alone cannot justify
omitting the strong filter. Scaling $[23/64,1,-2]$ by $2^{53}-5$
leaves $[13/64,1,-5770237022568446]$, with the last two bands touching.

The earlier stream results still apply. `fastSumRaw_normal` and
`scaleRaw_normal` require disjoint bands in the merged tail or
low/high product stream respectively. Their `*_nonadjacent` variants
use `spaced` to require an extra vacant bit. `ScaleSpaced xs a`
suffices for strict gaps when $H(x)+H(a)+1 < L(y)+L(a)$ for all
earlier/later input words $x,y$. The general nonadjacent scale theorem
needs no such spacing or product-stream premise.

## Chaining without shape scans

[Compose.Defs](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Linear/Compose/Defs.lean)
and [Compose.Thms](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Linear/Compose/Thms.lean)
are in `Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose`.
**Validate external lists before arithmetic.** `Compose.input? xs`
accepts a nonadjacent list unchanged. For a zero-free normal list with
touching bands, use `Packed.Linear.compress? xs`. For an arbitrary
list, first call `Packed.normalize?`, then the linear compressor.
Each stage can reject. The arithmetic functions below take plain lists
and rely on the stated input conditions.

| Operation | Required shape | Exact result and maximum length |
| --- | --- | --- |
| `Compose.sum? xs ys` | Both strong, including nonadjacent | Sum, $m+n$ |
| `Compose.scale? o xs a` | Nonadjacent `xs` | Scalar multiple, $2m$ |
| `Compose.product? o xs ys` | Nonadjacent `xs` | Product, $2mn$ |

Choose `Packed.ops` or `Packed.fusedOps` for `o` and use
`Expansion.Linear.Scale.split_backend` or `fused_backend` in proofs.
Every successful result under these conditions is nonadjacent.
`sum_spec` and `sum_strong_spec` use the normality of the raw fast sum
to justify raw compression, even when the intermediate fails the strong
filter. `scale_spec` uses preservation of nonadjacency. `product_spec`
scales the left list by each right-hand word and combines rows from last
to first with the repaired sum. An empty suffix result needs no addition.
`product_finite` proves finiteness of the right words on success, even
for an empty left list. Their order and shape are immaterial.

No shape scan runs between arithmetic passes or on their outputs.
`reusable` proves that an output would pass the entry test and meets
the strong fast-sum precondition. `sign_eq` gives the exact three-way
sign using the leading word and emptiness. The
[checked chain](../../../../Silmaril/Numeric/Expansion/Integration/Packed/Linear/Compose/Tests.lean)
combines the two counterexamples, both product backends and a final
cancellation exposing $101/64$.

The composition uses the generic raw passes, which retain their local
magnitude tests and numerical zero elimination. Every scalar must be
finite. All products, sum heads, required virtual addends and both
compression passes must succeed. A representable final value does not
ensure success. Only the individual passes are linear in word count.
Successive rows can enlarge the accumulator, so the product length
bound gives no linear running-time guarantee.

## Verification

```bash
lake build --wfail +Silmaril.Numeric.Expansion.Integration.Packed.Tests \
  +Silmaril.Numeric.Expansion.Integration.Packed.Linear.Tests \
  +Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose.Tests
for m in Silmaril.Numeric.Expansion.Integration.Packed.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Integration.Packed.{Transforms,Bands,Separation,Fused} \
         Silmaril.Numeric.Expansion.Integration.Packed.Linear.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.{Gap,Transforms,Scale,Shape} \
         Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.Compose.Arithmetic; do
  lake env leanchecker "$m" || exit 1
done
```

## References

- [IEEE 754-2019](https://doi.org/10.1109/IEEESTD.2019.8766229), §§3.4, 4.3.1 and 5.4.1.
- T. J. Dekker, [*A floating-point technique for extending the available precision*](https://doi.org/10.1007/BF01397083), 1971.
- T. Ogita, S. M. Rump and S. Oishi, [*Accurate Sum and Dot Product*](https://doi.org/10.1137/030601818), §3, 2005.
- J. R. Shewchuk, [*Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric Predicates*](https://www.cs.cmu.edu/~quake/robust.html), §2, 1997.
