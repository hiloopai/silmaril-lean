# What value does an encoding represent?

Import [`Silmaril.Numeric.Approx.Core.Defs`](../../../../Silmaril/Numeric/Approx/Core/Defs.lean)
for the classes and observations, or [`Core.Thms`](../../../../Silmaril/Numeric/Approx/Core/Thms.lean)
for their laws. Open `Silmaril.Numeric.Approx`.

## Choose one point interpretation

| Possible observations | Instance to supply | Projection |
| --- | --- | --- |
| Finite reals | `RealView α` | `toReal x : ℝ` |
| Finite reals and infinities | `ExtendedView α` | `toExtended x : EReal` |
| Finite reals, infinities and NaN | `GeneralView α` | `toValue x : Value` |

Supply the first row that covers the format. Each row automatically supplies
the next. There are no reverse instances. Leave the derived instances in
place so all clients use the same interpretation.

`Value` is `WithNaN EReal`. Use `Value.finite r`, `Value.negInf`,
`Value.posInf`, or `.nan`. The observation forgets zero sign and collapses
every NaN sign, payload and signaling state. Keep those distinctions in the
encoding when an operation can observe them. `StandardNaN α` optionally
designates one encoding `nan` with a proof of `IsNaN nan`.

`IsFinite` excludes precisely the two infinities and NaN. `OrderedEq`,
`OrderedLT` and `OrderedLE` compare observations across types. All three
are false with NaN on either side, including NaN compared with itself.
Lean equality of observations is reflexive, including at `.nan`.
`WithNaN` lifts `⊥` and `⊤` as constants when available. It installs
no order or arithmetic.

## Recover an exact value when available

The finite roots are `ℝ`, `ℚ`, `Silmaril.Numeric.Exact.Decimal` and
`Dyadic`. For a finite root `κ`, `Extended κ` is Mathlib's
`WithBot (WithTop κ)` and `General κ` is `WithNaN (Extended κ)`.
Use `Extended.finite x` for the interior and `.num e` to wrap an
extended value. `EReal` itself has the identity extended interpretation.

| Additional instance | Result | Coherence equation |
| --- | --- | --- |
| `ExactView α κ` | `toExact x : κ` | `toReal (toExact x) = toReal x` |
| `ExtendedExactView α κ` | `toExtendedExact x : Extended κ` | `toExtended (toExtendedExact x) = toExtended x` |
| `GeneralExactView α κ` | `toGeneralExact x : General κ` | `toValue (toGeneralExact x) = toValue x` |

Choose the target with a result annotation or `(κ := ℚ)`. The
`coherent` field ties each map to the existing point interpretation.
The maps lift through both levels and through the wrappers, preserving
specials. Identity views and the [exact embeddings](exact-values.md)
from dyadics to decimals and rationals and from decimals to rationals
are available. No projection rounds.

`Representable α v` means that some `x : α` has `toValue x = v`.
This image can include specials and omit values between finite endpoints.
Bounds, lattice spacing, rounding and error estimates require separate
format-specific laws.

## Interpret an enclosure

For a format that can denote several values, implement `Enclosure α`
directly. `enclose x : Set Value` may contain infinities or NaN and may
be empty or disconnected. A point interpretation already gives the
singleton `{toValue x}`. Sets of observations have the identity enclosure.

`IsPoint x` asserts that the whole enclosure equals a singleton.
`point x h` requires this proof and uses classical choice.
`mem_enclose_iff` identifies the unique member, and
`point_eq_toValue` recovers an existing point interpretation.
There is no instance that assigns a point to an arbitrary enclosure.

## Check the contracts

The [regressions](../../../../Silmaril/Numeric/Approx/Core/Tests.lean)
exercise mixed roots, exact special values, absent reverse instances,
unordered comparisons, and empty and two-member enclosures.
Run from the repository root with the pinned toolchain and dependencies.

```sh
lake build --wfail +Silmaril.Numeric.Approx.Core.Defs \
  +Silmaril.Proofs.Numeric.Approx.Core.Values \
  +Silmaril.Numeric.Approx.Core.Thms +Silmaril.Numeric.Approx.Core.Tests
```
