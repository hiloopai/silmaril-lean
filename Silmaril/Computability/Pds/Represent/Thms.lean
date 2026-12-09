module

public import Silmaril.Computability.Pds.Represent.Defs
public import Silmaril.Computability.UniformHaltingClock.Thms
import Silmaril.Proofs.Computability.Pds.Represent

/-!
# Raw bit lists as natural numbers: the theorems

The representation is lossless (`decodeBits_encodeBits`, `decodeBits_eq_some_iff`), its word is
exactly one bit longer than the raw list (`binary_size_encodeBits`), and `0` is the one number
outside its image (`decodeBits_eq_none_iff`). The language transfer is an exact `iff` on the
image (`natLanguage_encodeBits`) and rejects `0` (`not_natLanguage_zero`).

The wrapper's runs are exact: on `encodeBits bs` it spends `stripCost |bs| = 2 |bs| + 4`
transitions stripping the sentinel and then runs the body transition for transition with the
body's answer (`wrap_returns`); on `0` it answers `false` after two (`wrap_returns_zero`). With
the clock arithmetic this turns any `HasRawTimeDecider` into `HasTimeDecider` for the binary
encoding (`hasTimeDecider_natLanguage`), and in particular into `Complexity.EXPTIME .binary`
(`exptime_natLanguage`).
-/

public section

namespace Silmaril.Computability.Pds.Represent

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock

/-! ## The representation -/

theorem encodeBits_ne_zero (bs : List Bool) : encodeBits bs ≠ 0 :=
  Proofs.Computability.Pds.Represent.encodeBits_ne_zero bs

/-- The binary word of `encodeBits bs` is `bs` followed by the sentinel, in the real `Nat.bits`
order (least significant bit first). -/
theorem bits_encodeBits (bs : List Bool) : (encodeBits bs).bits = bs ++ [true] :=
  Proofs.Computability.Pds.Represent.bits_encodeBits bs

/-- **Lossless.** -/
theorem decodeBits_encodeBits (bs : List Bool) : decodeBits (encodeBits bs) = some bs :=
  Proofs.Computability.Pds.Represent.decodeBits_encodeBits bs

theorem encodeBits_injective : Function.Injective encodeBits :=
  Proofs.Computability.Pds.Represent.encodeBits_injective

/-- Decoding succeeds exactly on the image, and inverts the encoding there. -/
theorem decodeBits_eq_some_iff (n : Nat) (bs : List Bool) :
    decodeBits n = some bs ↔ encodeBits bs = n :=
  Proofs.Computability.Pds.Represent.decodeBits_eq_some_iff n bs

/-- **`0` is the only number outside the image.** -/
theorem decodeBits_eq_none_iff (n : Nat) : decodeBits n = none ↔ n = 0 :=
  Proofs.Computability.Pds.Represent.decodeBits_eq_none_iff n

/-- **Canonical length**: the binary input is exactly one bit longer than the raw list. -/
theorem binary_size_encodeBits (bs : List Bool) :
    InputEncoding.binary.size (encodeBits bs) = bs.length + 1 :=
  Proofs.Computability.Pds.Represent.binary_size_encodeBits bs

/-- The decoded list is one bit shorter than the binary input. -/
theorem length_of_decodeBits {n : Nat} {bs : List Bool} (h : decodeBits n = some bs) :
    bs.length + 1 = InputEncoding.binary.size n := by
  rw [← (decodeBits_eq_some_iff n bs).mp h, binary_size_encodeBits]

/-- **The exact iff on the image.** -/
theorem natLanguage_encodeBits (L : List Bool → Prop) (bs : List Bool) :
    natLanguage L (encodeBits bs) ↔ L bs :=
  Proofs.Computability.Pds.Represent.natLanguage_encodeBits L bs

/-- `0` represents no raw list, so it is in no represented language. -/
theorem not_natLanguage_zero (L : List Bool → Prop) : ¬ natLanguage L 0 :=
  Proofs.Computability.Pds.Represent.not_natLanguage_zero L

theorem natLanguage_iff (L : List Bool → Prop) (n : Nat) :
    natLanguage L n ↔ ∃ bs, decodeBits n = some bs ∧ L bs :=
  Proofs.Computability.Pds.Represent.natLanguage_iff L n

/-! ## The wrapper -/

/-- **The wrapper on a represented raw list**: `stripCost |bs|` stripping transitions, then the
body's exact run and answer. -/
theorem wrap_returns {p : Program} {bs : List Bool} {result : Bool} {steps : Nat}
    (h : RawReturns p bs result steps) :
    (wrap p).Returns .binary (encodeBits bs) result (stripCost bs.length + steps) :=
  Proofs.Computability.Pds.Represent.wrap_returns h

/-- **The wrapper on `0`**: a halt answering `false` after exactly two transitions, for every
body. -/
theorem wrap_returns_zero (p : Program) : (wrap p).Returns .binary 0 false 2 :=
  Proofs.Computability.Pds.Represent.wrap_returns_zero p

/-- Both clock kinds are monotone in the size. -/
theorem budget_mono (kind : ClockKind) (clock : PolynomialClock) {m n : Nat} (h : m ≤ n) :
    kind.budget clock m ≤ kind.budget clock n :=
  Proofs.Computability.Pds.Represent.budget_mono kind clock h

/-! ## The class transfer -/

/-- A raw decider of either clock kind gives a binary-input decider of the same kind for the
represented language. -/
theorem hasTimeDecider_natLanguage {kind : ClockKind} {L : List Bool → Prop}
    (h : HasRawTimeDecider kind L) : HasTimeDecider kind .binary (natLanguage L) :=
  Proofs.Computability.Pds.Represent.hasTimeDecider_natLanguage h

/-- **The representation bridge to the repository's `EXPTIME`.** -/
theorem exptime_natLanguage {L : List Bool → Prop} (h : HasRawTimeDecider .exponential L) :
    Complexity.EXPTIME .binary (natLanguage L) :=
  hasTimeDecider_natLanguage h

theorem p_natLanguage {L : List Bool → Prop} (h : HasRawTimeDecider .polynomial L) :
    Complexity.P .binary (natLanguage L) :=
  hasTimeDecider_natLanguage h

end Silmaril.Computability.Pds.Represent

end
