module

public import Silmaril.Computability.Complexity.Rational.Defs
public import Silmaril.Computability.Complexity.SetComputable
public import Mathlib.Computability.RE

/-! # Effective rational presentations

`computablePredClass` is the class of Nat languages decided by a Mathlib
`ComputablePred`. It is closed under preimage along any computable function,
which is what the generic transport lemmas of `Complexity.Rational` ask for.
It is a local view of Mathlib's computability. It is not a resource-bounded
class, and nothing here concerns `P`, `NP`, `PSPACE` or `EXPTIME`.

`decodeRatSigned` is a second simple presentation, with an explicit sign:
`Nat.pair s (Nat.pair n d)` reads as `±n / (d + 1)`, negative when `s ≠ 0`.
`signedToRat` and `ratToSigned` translate codes between it and `decodeRat`.
Both translations are primitive recursive.
-/

@[expose] public section

namespace Silmaril.Computability.Complexity.ClassSet

/-- Nat languages with a computable membership predicate. -/
abbrev computablePredClass : Class := COMPUTABLE

abbrev NatCOMPUTABLE : Class := COMPUTABLE

/-- Sign-and-magnitude presentation: `Nat.pair s (Nat.pair n d)` reads as
`n / (d + 1)` when `s = 0` and `-n / (d + 1)` otherwise. -/
def decodeRatSigned (m : Nat) : ℚ :=
  (if m.unpair.1 = 0 then (m.unpair.2.unpair.1 : ℚ) else -(m.unpair.2.unpair.1 : ℚ)) /
    ((m.unpair.2.unpair.2 : ℚ) + 1)

/-- Translate a `decodeRatSigned` code into a `decodeRat` code. -/
def signedToRat (m : Nat) : Nat :=
  Nat.pair
    (if m.unpair.1 = 0 then 2 * m.unpair.2.unpair.1 else 2 * m.unpair.2.unpair.1 - 1)
    m.unpair.2.unpair.2

/-- Translate a `decodeRat` code into a `decodeRatSigned` code. -/
def ratToSigned (m : Nat) : Nat :=
  Nat.pair (m.unpair.1 % 2) (Nat.pair (m.unpair.1 / 2 + m.unpair.1 % 2) m.unpair.2)

end Silmaril.Computability.Complexity.ClassSet
