# Exact binary sums and dot products

[Definitions](../../../../Silmaril/Numeric/Superaccumulator/Defs.lean) and
[theorems](../../../../Silmaril/Numeric/Superaccumulator/Thms.lean) use the
namespace `Silmaril.Numeric.Superaccumulator`. For a binary interchange
format `F`, `sumWith mode xs` rounds the sum once. `dotWith mode pairs`
rounds the sum of exact products once. Each pair supplies both operands.
Inputs and output have the same format. The result contains the packed word
and all five IEEE status flags.

## Dense Kulisch representation

Let `q = F.fmt.qmin`, `t = F.t` and `E` be the biased exponent field.
For finite words the signed `significand` is the signed fraction at exponent
zero and the signed sum of the fraction and 2ᵗ otherwise.
`shift = max(E − 1, 0)` aligns the low bit. Both functions return zero
for special words.

| Operation | Integer contribution | Weight of bit zero |
| --- | --- | --- |
| `scalarTerm a` | signed significand × 2^shift | 2^q |
| `dotTerm a b` | product of signed significands × 2^(shift a + shift b) | 2^(2q) |

`scalarTerm_finite` and `dotTerm_finite` identify the scaled integers with
the signed decoded value and product. `dotTerm_eq` identifies the second
integer with the product of the two scalar integers. `sumState_spec` and
`dotState_spec` compare the dense reduction with a list of decoded
`Std.exactConvert` or `Std.exactMul` outcomes. Special terms contribute
zero to the rational sum and set presence bits. For finite terms the dense
path uses only integer and field operations until finalization.

## Capacity

The largest finite shift is 2^w − 3 for `w` exponent bits.
`termBits_exponent` gives B = t + 1 + maxShift = emax + 1 − q.
The term magnitude is strictly below 2^B for sums and 2^(2B) for dots.

| Format | q | B | 2B |
| --- | ---: | ---: | ---: |
| binary16 | −24 | 40 | 80 |
| binary32 | −149 | 277 | 554 |
| binary64 | −1074 | 2098 | 4196 |
| binary128 | −16494 | 32878 | 65756 |

For either grid let b be its magnitude bit count. `State.Bounded` says
|total| ≤ count × (2^b − 1). It holds at every merge of bounded states.
The count is the list length, including special terms. For count ≤ n,
`signed_capacity` gives the signed range at width b + ⌈log₂ n⌉ + 1
(with zero extra count bits for n = 0). `word_exact` and `word_merge`
prove exact signed readback and addition at that width. This is a sufficient
width for the total alone. The executable dense state uses Lean's arbitrary
precision `Int` and `Nat`. No fixed allocation or throughput is assumed.

## Implementing another representation

`State F .sum` and `State F .dot` keep the grids distinct. Start with
`{}`, then merge `ofScalar a` or `ofProduct a b` into the state.
`sumState` and `dotState` use a left fold. `reduce_append`, `reduce_perm`
and `reduction_eq` preserve the **whole state** across partitions,
permutations and binary merge trees, including empty partitions.
Reordering a dot product permutes intact pairs.

A binned or chunked representation can use `significand` and `shift`
directly, with `scalarSummary` or `dotSummary` and `Summary.merge`.
Prove that reconstruction gives the integer in `sumState_total` or
`dotState_total` and the same summary. `finish_congr` then gives identical
results via `State.finish`. The count is needed for capacity, but does
not affect rounding.

## Delivery policy

The reference specifies a deterministic, order-independent reduction.
`referenceSummary_eq` characterizes each presence bit over the full list.

- A signaling NaN, a zero times infinity, or infinities of both signs
  produce a canonical positive quiet NaN with invalid operation raised.
  A quiet NaN elsewhere cannot suppress invalid.
- Otherwise a NaN produces the same canonical word with no flags.
  Otherwise an infinite term determines the signed infinity with no flags.
  A product uses the XOR of operand signs.
- Empty input gives +0. At exact zero, unanimous finite signs are preserved.
  Mixed signs, including cancellation, give −0 only toward negative infinity.
  Rounding a nonzero exact value to zero preserves its sign.
- Only the final finite rounding can raise overflow, underflow or inexact.
  Tininess is detected after rounding. Division by zero is never requested.

`sumWith_eq` and `dotWith_eq` give full result equality with
[`Binary.deliver`](../../../../Silmaril/Numeric/Ieee754/Thms.lean) on the
rational reference. The corresponding `_spec` theorems establish
`Std.Deliver` for every rounding mode. For finite terms, `reference_round`
identifies the exact sign and magnitude in `Std.RoundSpec`. `finish_error` applies the
[nearest-even precision bound](rounding-precision.md) to a final magnitude
at most the format's maximum finite value.

The single rounding and special-value precedence are the contract of these
reductions. No equivalence to sequential IEEE additions, hardware dot
instructions or a particular NaN payload propagation rule is assumed.

## References and checks

- [IEEE 754-2019](https://standards.ieee.org/ieee/754/6210/), §§3.4, 4.3,
  6.2–6.3, 7 and 9.4 for interchange encoding, rounding, exceptional
  values, flags and reduction operations.
- U. Kulisch and V. Snyder,
  [The exact dot product as basic tool for long interval arithmetic](https://doi.org/10.1007/s00607-010-0127-7),
  *Computing* 91, 307–313.

[Kernel examples](../../../../Silmaril/Numeric/Superaccumulator/Tests.lean)
compare complete binary64 results at cancellation, subnormal, tie, overflow
and exceptional-value boundaries.

```sh
lake build --wfail +Silmaril.Numeric.Superaccumulator.Thms +Silmaril.Numeric.Superaccumulator.Tests
```
