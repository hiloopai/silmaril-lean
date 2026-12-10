# Approximation witnesses

A `Witness A S` is a pair in the order `⟨approx, actual⟩`. It records a
specification without asserting accuracy. Each carrier can be plain, extended
or admit NaN, independently of the other. The
[core point and exact views](approximation-core.md) forward to `approx`.
`SymbolicView.symbolicValue` observes `actual` separately.

[Definitions](../../../../Silmaril/Numeric/Approx/Witness/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Approx/Witness/Thms.lean) ·
[Tests](../../../../Silmaril/Numeric/Approx/Witness/Tests.lean)

## Evaluation and erasure

`map` takes an explicit cast for each component. `lift₂` takes independent
binary operations, possibly with different input and output types. The
operators `+` and `*` use the respective carrier instances. Casts and
operations can change either observation. No agreement law is implicit.

`ErasedWitness A S` stores `Erased S` as the second field. Its casts and
lifts take the symbolic function inside `Erased` too. For example,

```lean
open Silmaril.Numeric.Approx

def x : ErasedWitness ℚ ℝ := ⟨1, .mk (1 / 3)⟩
def result := x + x * x
```

The executable result has approximation 2. Logically its actual value is
1/3 + (1/3)². Use `Erased.mk` directly to introduce noncomputable data.
`erase` converts an existing full pair. The inverse `reveal` is
noncomputable. The two round trips, `reveal_map`, `reveal_lift₂`,
`reveal_add`, `reveal_mul` and `error_erase` preserve the logical account
of the computation.

## Comparison and error

`Witness.compare?` needs a coherent exact rational observation of each
approximation. It never asks for a symbolic view. By `compare?_cases`,
`some .lt`, `some .eq` and `some .gt` mean ordered less, equal and greater
in the core. `none` means at least one approximation is NaN. The core's
logical relations also work without executable rational views.

Representation equality in Lean includes both components, even after erasure
(`eq_iff`, `erase_inj`). There is no pair `Ord` or `DecidableEq` instance
based on numeric comparison. `ComparisonCorrect` requires the same four-way
outcome on the actual values. For finite inputs, `comparisonCorrect_of_margin`
suffices when the absolute approximate gap strictly exceeds the sum of the
two absolute error budgets. At the boundary the actual values can coincide.

`Witness.error` is a logical `ENNReal` quantity. Its policy is total.

| Observations | Error |
| --- | --- |
| Both finite | Absolute real difference |
| Both positive infinity or both negative infinity | Zero |
| Opposite infinities or one finite and one infinite | ⊤ |
| Either NaN, including two NaNs | ⊤ |

By `valueError_eq_zero`, zero error is exactly ordered equality. In
particular a pair can agree on an unordered comparison and have infinite error.

## Two separately rounded operations

Let `a,b,c` approximate `x,y,z` with absolute error budgets `ex,ey,ez`.
Suppose multiplication delivers finite `p` with `|p − b*c| ≤ dm` and
addition delivers finite `r` with `|r − (a+p)| ≤ da`. Then
`add_mul_bound` gives

```text
|r − (x + y*z)| ≤ da + ex + dm + ey*|z| + |b|*ez.
```

The identity `b*c − y*z = (b−y)*z + b*(c−z)` explains the use of one
actual and one approximate magnitude. Addition uses the delivered intermediate
product, so this bound describes a nonfused computation. It supplies neither
a rounding estimate for a particular format nor a finite bound on overflow.

`Finite w a x ex` records both finite observations and the real inequality.
`Finite.of_error_le` and `Finite.error_le` connect it to the total error.
`Finite.add` and `Finite.mul` accept arbitrary carriers with proofs about
the delivered observations. For real actuals, `lift_add`, `lift_mul` and
`lift_add_mul` derive the symbolic observation from the lift. Use
`finite_reveal` to transport input certificates and `erased_add_mul`
for the erased operator expression.

## Check

At the repository root with the pinned toolchain and dependencies,

```sh
lake build --wfail Silmaril.Proofs.Numeric.Approx.Witness.Propagation \
  Silmaril.Proofs.Numeric.Approx.Witness.Observations Silmaril.Numeric.Approx.Witness.Tests
make check CHECK_TARGETS='+Silmaril.Numeric.Approx.Witness.Tests'
```
