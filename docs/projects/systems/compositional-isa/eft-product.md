# Error-free binary64 products

[Definitions](../../../../Silmaril/Numeric/EFT/Product/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/EFT/Product/Thms.lean) ·
[Proofs](../../../../Silmaril/Proofs/Numeric/EFT/Product) ·
[Kernel tests](../../../../Silmaril/Numeric/EFT/Product/Tests.lean)

`Silmaril.Numeric.EFT.Product` provides three straight-line algorithms on
[packed IEEE binary64](floating-point.md). They return a
[`DoubleDouble`](double-double.md). Its `toRat?` sums the two finite words
exactly and returns `none` for a nonfinite word. Both zero signs denote zero.
The functions run without checking the theorem hypotheses.

## Operation order

Each operator rounds once to nearest, ties to even, with gradual underflow.
Write $R$ for this rounding. In `split` the sequence is

$$c=R((2^{27}+1)x),\quad b=R(c-x),\quad h=R(c-b),\quad l=R(x-h).$$

Both product transforms start with $p=R(xy)$. In `twoProd`, split $x$ into
$(u,v)$ and $y$ into $(w,z)$. The remaining operations are

$$r=R(p-R(uw)),\quad s=R(r-R(vw)),\quad k=R(s-R(uz)),\quad l=R(R(vz)-k).$$

In `twoProdFma` the low word is `Binary.fma a b (-p)`. This rounds $xy-p$
once. Negation flips the packed sign bit. Only this variant calls FMA.
Neither algorithm computes the correction with a wider floating-point format.
The statements concern the two decoded values. They give no accumulated
flag, zero-sign, compiler contraction, reassociation or hardware guarantee.

## Split and TwoProduct

`Significand e x` means $x=m2^e$ for a signed integer $m$ with
$2^{52}\le |m|\le 2^{53}-1$. For a normal input the exponent $e$ is the
unbiased leading exponent minus 52.

| Theorem | Sufficient conditions on finite inputs |
| --- | --- |
| `split_exact` | A significand at $-1074\le e\le 942$ |
| `twoProd_exact` | Both significands in the split window and $-1074\le e+d\le 917$ |

The equivalent field check in `twoProd_exact_of_fields` uses only the biased
exponents. Each must lie in $[1,2017]$ and their sum in $[1076,3067]$.
`normal_significand` derives the finite value and its significand from the
encoded input, with $e$ equal to the exponent field minus 1075.

For Split, $c$ and $b$ are multiples of $2^{e+27}$. Even if $c$ crosses
a power of two, $|c-x|$ lies between $2^{e+79}$ and $2^{e+80}$.
The first significand in the binade is handled separately. The second
round therefore leaves an error of at most $2^{e+26}$. The last two
subtractions are exact. The theorem gives $h+l=x$, $|h|\le 2^{e+53}$
and $|l|\le 2^{e+26}$ on the respective lattices $2^{e+27}$ and $2^e$.
Either endpoint coefficient of magnitude $2^{26}$ is itself a power of two.

Let $t=e+d$. All four limb products fit. The rounded product lies on
the $2^{t+52}$ lattice and $|xy-p|\le 2^{t+52}$. Bounding the rational
corrections backwards gives $|k|\le 2^{t+53}$, $|s|\le 2^{t+80}$ and
$|r|\le 2^{t+81}$. The proof then follows the packed subtractions
forwards, using their respective lattices to show that each is exact.
Thus the returned low word has value $xy-p$ and the pair sums to $xy$.

The upper bounds leave room up to $2^{1023}$ for the large intermediates.
The lower sum bound permits subnormal partial products and corrections.
These conservative windows exclude zero and subnormal inputs to the
non-fused theorem. There is no implicit rescaling. Extending the windows
or adding a scaled variant requires a separate proof.

## Fused correction

For finite inputs with $|xy|\le M$ (largest finite binary64),
`twoProdFma_exact_iff` characterizes exact reconstruction by a single
condition, `Multiple (-1074) (x*y)`. The exact product must be an integer
multiple of $2^{-1074}$. This includes zeros and can include subnormal
operands or products.

[`Precision.product_rep`](rounding-precision.md) gives a product coefficient
of at most 106 bits. Take the coarser of its quantum and $2^{-1074}$.
The product is aligned there. Either it fits already, or the rounded
product is also aligned and the half-quantum bound makes the difference
fit in 53 bits. `twoProdFma_exact` proves that the actual fused operation
delivers this difference. Conversely, `pair_multiple` proves that *every*
finite binary64 pair sums to a multiple of $2^{-1074}$.

For example, multiplying $(1+2^{-52})2^{-970}$ by $1+2^{-52}$ leaves
exactly $2^{-1074}$ in the low word. Halving the first input leaves a
normal high word but an unrepresentable $2^{-1075}$ correction. At the
other end of the range, multiplying $M$ by 1 overflows the splitter
while the fused transform returns $(M,0)$.

## References

- T. J. Dekker, [*A floating-point technique for extending the available
  precision*](https://doi.org/10.1007/BF01397083), Numerische Mathematik
  **18** (1971), 224–242.
- T. Ogita, S. M. Rump and S. Oishi, [*Accurate Sum and Dot Product*](https://doi.org/10.1137/030601818),
  SIAM Journal on Scientific Computing **26** (2005), 1955–1988.
  Algorithms 3.2, 3.3 and 3.5 specify the operation orders used here.
- [IEEE 754-2019](https://doi.org/10.1109/IEEESTD.2019.8766229),
  §§3.4, 4.3.1 and 5.4.1 for binary encodings, rounding and fused arithmetic.

## Check

```bash
lake build --wfail +Silmaril.Numeric.EFT.Product.Tests
for m in Silmaril.Numeric.EFT.Product.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.EFT.Product.{Rounding,Packed,Split,Dekker,Fma}; do
  lake env leanchecker "$m" || exit 1
done
```
