# Exact dyadic and finite decimal values

The [definitions](../../../../Silmaril/Numeric/Exact/Defs.lean) and
[checked laws](../../../../Silmaril/Numeric/Exact/Thms.lean) in
`Silmaril.Numeric.Exact` are independent of IEEE formats and ISA profiles.
Both types identify equal values across scales and have a single zero.

| Interface for `T = Dyadic` or `Decimal` | Contract |
| --- | --- |
| `T.ofScaled (m e : Int) : T` | Signed coefficient times the base raised to the signed exponent |
| `T.toRat : T → ℚ`, `T.toReal : T → ℝ` | Injective rational interpretation and its cast to the reals |
| `T.ofRat? : ℚ → Option T` | Returns `some x` exactly when the input equals `x.toRat`, and `none` exactly when no such value exists |
| `Dyadic.toDecimal : Dyadic → Decimal` | Injective and preserves both interpretations, zero, one, addition, subtraction, negation and multiplication |

## Representation and range

- `Dyadic` re-exports [Lean's canonical dyadics](https://github.com/leanprover/lean4/blob/67dafde474fbaf278d6d7f822068549bf6e532fa/src/Init/Data/Dyadic/Basic.lean)
  with [Mathlib's real interpretation](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Data/Dyadic.lean).
  The constructor supplies precision `-e` to `ofIntWithPrec`.
- `Decimal` stores a reduced rational whose denominator divides some power of ten.
  It inherits executable arithmetic and the commutative ring laws from the subring.
  `Decimal.exists_ofScaled` proves every value admits a finite decimal expansion.
- For reduced denominator `d`, both conversions use `d.log2`. A dyadic is already
  exact at this precision. The decimal test checks `d ∣ 10 ^ d.log2`. In the
  [completeness proof](../../../../Silmaril/Proofs/Numeric/Exact/Values.lean),
  each prime multiplicity in `d` is bounded by `d.log2`. Execution needs no factorization.
- `Dyadic.toDecimal_ofScaled_neg` proves that the image of `m × 2⁻ⁿ` equals
  `(m × 5ⁿ) × 10⁻ⁿ` for every signed `m` and natural `n`. Nonnegative exponents
  give integers. Both inclusions in `Dyadic ⊂ Decimal ⊂ ℚ` are strict.
  The witnesses are `1/10` and `1/3`, respectively.

## Integration boundary

[Compatibility](../../../../Silmaril/Numeric/Exact/Compatibility.lean) relates
the constructors to `Ieee754.Conformance.dyadic`, `Ieee754.Decimal.Number.value`
and `DecimalText.finish`. It uses the formatter's `dyadic_decimal_value` theorem
for unsigned coefficients. Import this module only where those APIs are needed.

Literal elaborators can pass signed coefficients and exponents to `ofScaled`.
Rounding functions can consume `toRat`. Keep any required zero sign and original
scale separately. This slice supplies no literal syntax, rounding policy, general
division, IEEE decimal floating-point format, or instruction semantics.

## Reproduce

The [tests](../../../../Silmaril/Numeric/Exact/Tests.lean) include kernel reductions,
symbolic simplification, executable regressions at scale 1200 and axiom checks.

```bash
lake build --wfail +Silmaril.Numeric.Exact.Tests +Silmaril.Numeric.Exact.Compatibility
for m in Silmaril.Numeric.Exact.{Defs,Thms,Tests,Compatibility} Silmaril.Proofs.Numeric.Exact.Values; do
  lake env leanchecker "$m" || exit 1
done
```
