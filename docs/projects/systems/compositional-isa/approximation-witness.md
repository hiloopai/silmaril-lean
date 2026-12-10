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

## Real specifications for IEEE arithmetic

[IEEE lifts](../../../../Silmaril/Numeric/Approx/Witness/IEEE.lean) ·
[x87 error bounds](../../../../Silmaril/Numeric/Approx/Witness/IEEEThms.lean) ·
[Arithmetic examples](../../../../Silmaril/Numeric/Approx/Witness/IEEETests.lean)

Both `Witness` and `ErasedWitness` expose `F32Real`, `F64Real` and
`X87Real`. They reuse the [format views](approximation-formats.md). The
actual component is a real number even when a computation on the approximate
component overflows or returns NaN.

On the first two types, `+` and `*` use the existing
[F32 and F64 operators](../../../../Silmaril/Numeric/Ieee754.lean)
with nearest-even rounding and the model's canonical arithmetic NaN.
The examples check that the binary32 computation
`−1 + (1 + 2⁻²³) * (1 − 2⁻²³)` returns positive zero with error `2⁻⁴⁶`.
For explicit rounding and flags, use `liftResult` with
[`Binary.addWith` or `Binary.mulWith`](../../../../Silmaril/Numeric/Ieee754/Defs.lean)
on binary carriers. For example, given `u v : ErasedWitness Binary32 ℝ`,

```lean
ErasedWitness.liftResult (Binary.mulWith .towardZero) (.mk (· * ·)) u v
```

`project_liftResult` recovers the entire underlying result, including flags.
These binary carriers have their own positive canonical quiet NaN policy.

### Controlled x87 addition and multiplication

`X87Real` uses `Formats.Supported80`. Check raw words with
`Supported80.ofRaw?` before constructing a pair. Unsupported encodings are
rejected. Supported images, including pseudo-denormals, keep their original bits.

Call `Witness.x87?` or `ErasedWitness.x87?` with `.add` or `.mul`, the
two separate 2-bit control fields and the operands. For example,
`ErasedWitness.x87? .add 0 2 u v` rounds upward with 24 significant bits.
The extended exponent range applies at every precision.

| Bits | PC (9–8) | RC (11–10) |
| --- | --- | --- |
| 00 | 24 significant bits | Nearest, ties to even |
| 01 | Reserved, returns `none` | Toward negative infinity |
| 10 | 53 significant bits | Toward positive infinity |
| 11 | 64 significant bits | Toward zero |

The operation runs the [standard x87 profile](../../../../Silmaril/Numeric/Ieee754/Std/Isa.lean)
with the hardware reading and its NaN selection, then checks the packed image.
If that check fails the result is `none`. Success returns the pair and the
five IEEE flags for that operation. There is no implicit control setting,
sticky state or substitution for failure. `project_x87?` preserves the
entire optional result, `actual_x87?` identifies the actual on success and
`reveal_x87?` relates the two lifts.

`finite_x87_add`, `finite_x87_mul` and `error_x87_add_mul` apply the generic
rules to successful erased operations with supplied finite observations and
local error estimates. The last theorem permits different controls at the two
steps. These are reference-profile computations. Instruction execution,
exception masks, traps, stack effects, C1 and the denormal-operand flag are
outside their scope. No equivalence to the X86 executor is claimed.

## End-to-end nearest-even bounds

[Budget and flag accumulation](../../../../Silmaril/Numeric/Approx/Witness/Nearest.lean) ·
[Theorems](../../../../Silmaril/Numeric/Approx/Witness/NearestThms.lean) ·
[Tests](../../../../Silmaril/Numeric/Approx/Witness/NearestTests.lean)

In `ErasedWitness`, `error_binary_add_mul_rne` applies to every `BinaryReal F`,
including binary32 and binary64. Supply the three `Witness.Finite` input
certificates with signed rational approximations `a,b,c`, arbitrary real
actuals `x,y,z` and real input budgets `ex,ey,ez`. The two range checks are

```text
|b*c| ≤ f.maxFinite
|a + p| ≤ f.maxFinite, where p = rounded f (b*c).
```

Here `f = F.fmt`. Both checks use only the approximate inputs. The first
establishes that the product is finite with signed value `p`. An exact zero
can carry either sign. The second uses that delivered product. Checking
only the fused expression can miss intermediate overflow.

The theorem derives both finite outputs and local budgets from standard
delivery. With [`B(t) = Precision.errorBound f |t|`](rounding-precision.md),
the total error is at most `ENNReal.ofReal` of

```text
B(a+p) + ex + B(b*c) + ey*|z| + |b|*ez.
```

The budgets use half the least quantum below the least normal magnitude and
unit roundoff times magnitude otherwise. They can be positive for exact
operations. Gradual underflow is allowed. `binaryAddMul` returns the erased
operator expression together with the union of both operations' flags.
`project_binaryAddMul` also holds outside the finite range.

`error_x87_add_mul_rne` uses the same guards and budget with RC=00.
Both steps use the same supported PC. The format `f` is the selected
24-, 53- or 64-bit precision with extended exponent range. The theorem
proves that both profile calls succeed and keeps their flag records separate.
Each selected grid fits in the full storage grid. The
[extended storage theorem](../../../../Silmaril/Numeric/Ieee754/Precision/Extended80/Thms.lean)
then guarantees that the packed result is canonical and decodes exactly.
Changes of PC between operations, other rounding directions and the
separate `F32` and `F64` core-model wrappers retain the earlier conditional
bounds.

## Check

At the repository root with the pinned toolchain and dependencies,

```sh
lake build --wfail Silmaril.Proofs.Numeric.Approx.Witness.Propagation \
  Silmaril.Proofs.Numeric.Approx.Witness.Observations \
  Silmaril.Proofs.Numeric.Approx.Witness.Nearest \
  Silmaril.Numeric.Approx.Witness.Tests Silmaril.Numeric.Approx.Witness.IEEETests \
  Silmaril.Numeric.Approx.Witness.NearestTests
make check CHECK_TARGETS='+Silmaril.Numeric.Approx.Witness.Tests +Silmaril.Numeric.Approx.Witness.IEEETests +Silmaril.Numeric.Approx.Witness.NearestTests'
```
