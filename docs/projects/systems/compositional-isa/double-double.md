# Finite double-double reference arithmetic

[Definitions](../../../../Silmaril/Numeric/Ieee754/DoubleDouble/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Ieee754/DoubleDouble/Thms.lean) ·
[Kernel tests](../../../../Silmaril/Numeric/Ieee754/DoubleDouble/Tests.lean)

## Values and exceptional inputs

`DoubleDouble` holds two [IEEE binary64 encodings](floating-point.md).
`toRat?` adds their signed values exactly. Both zeros denote zero.
Infinity or NaN in either position gives `none`. The raw pair retains every
bit. `toDyadic?` and `toDecimal?` preserve the rational observation,
including failure, using the [canonical exact types](exact-values.md).

All rounds use nearest, ties to even, with gradual underflow. Exact rational
zero rounds to positive zero. The reference operations discard flags and
reject a high round to infinity. They do not propagate NaNs or model an ISA
instruction sequence.

## Exact transform and nonoverlap

For an exact rational sum $q$, `split?` computes $h=RN(q)$ and
$l=RN(q-h)$. Subtraction is exact in the rationals. This gives an executable
reference for the two outputs of an error-free sum without prescribing a
hardware sequence.

`normalize?` applies this split to a pair. The theorem `normalize_exact` requires
finite inputs and a finite high round. It proves $l=q-h$ and $h+l=q$,
including for subnormals and either operand order. The sufficient condition
$|q|\le M$ with $M$ the largest finite binary64 is stronger than necessary.

[The residual proof](../../../../Silmaril/Proofs/Numeric/Ieee754/DoubleDouble/Residual.lean)
uses the finer operand quantum $2^e$. A sum of magnitude at most $2^p 2^e$
is already on the grid. Above that threshold the rounded magnitude is also
a multiple of $2^e$. Comparing it with the coarser operand bounds the error
by the finer operand's magnitude, so the residual fits.

`Normalized` requires the high encoding to equal $RN(h+l)$.
`normalized_nearest` proves $|l|\le |h+l-c|$ for every signed candidate $c$
on the binary64 grid. This accounts for unequal gaps at powers of two.
Successful normalization is bitwise idempotent.

## Addition error and comparisons

`add?` splits the exact sum of four words, then normalizes the pair.
Rounding the residual can put the pair on a midpoint and change which high
word is even. Final normalization preserves the pair's value if it succeeds.
Both high rounds must be finite. The tests include an overflow at the
second high round caused by rounding the residual up to a midpoint.

For a successful addition with exact sum $q$ and returned value $v$,
`add_error` proves $|v-q|\le 2^{-106}|q|$. Both $q$ and $q-h$ are multiples
of $2^{-1074}$. A subnormal on that lattice rounds exactly. Otherwise the
[normal relative bound](rounding-precision.md) applies at each round.
`compose_error` also allows an absolute error floor for other inputs.

The coefficient lies between $2^{-113}$ and $2^{-64}$, the normal unit
roundoffs of binary128 and x87 extended. Actual errors need not follow this
ordering. The tests check these witnesses on the shared grids.

| Exact value | Pair of binary64 words | x87 extended | binary128 |
| --- | --- | --- | --- |
| $1+2^{-120}$ | Exact | Rounds to 1 | Rounds to 1 |
| $2^{-1075}$ | Impossible | Exact | Exact |
| $1+2^{-54}+2^{-112}$ | Impossible | — | Exact |

The impossibility proofs quantify over all pairs by applying the exact
transform to a hypothetical representation. No uniform 106-bit format,
correct rounding over all pairs, sharpness of the bound, or bound for a
sequence of hardware additions is claimed. FastTwoSum, multiplication and
division remain outside this development.

## Check

```bash
lake build --wfail +Silmaril.Numeric.Ieee754.DoubleDouble.Tests
for m in Silmaril.Numeric.Ieee754.DoubleDouble.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Ieee754.DoubleDouble.{Residual,Transform}; do
  lake env leanchecker "$m" || exit 1
done
```
