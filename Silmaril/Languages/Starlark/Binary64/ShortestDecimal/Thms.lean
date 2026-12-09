module

public import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Defs
public import Silmaril.Languages.Starlark.Binary64.Arithmetic.DecimalLiteral.Thms
public import Silmaril.Numeric.Ieee754.DecimalTie
import Silmaril.Proofs.Languages.Starlark.Binary64.ShortestDecimal

public section

namespace Silmaril.Languages.Starlark.Binary64

open Silmaril.Numeric.Ieee754
open Silmaril.Numeric.Ieee754.Binary64Signs (magnitudeBits withSign)
open Silmaril.Numeric.Ieee754.RationalRounding (roundPositive roundSigned)

/-- The exact cell for unsigned finite magnitudes, including zero, asymmetric
binade boundaries, and the open overflow endpoint at maximum finite. -/
theorem magnitudeRoundtripCell_iff (word : UInt64) (finite : word.toNat ≤ 0x7fefffffffffffff)
    (query : ℚ) (nonnegative : 0 ≤ query) :
    (magnitudeRoundtripCell word).accepts query = true ↔ roundPositive query = word :=
  Proofs.Languages.Starlark.Binary64.magnitudeRoundtripCell_iff word finite query nonnegative

theorem shortestDecimal?_none_iff (bits : UInt64) :
    shortestDecimal? bits = none ↔ 0x7fefffffffffffff < (magnitudeBits bits).toNat :=
  Proofs.Languages.Starlark.Binary64.shortestDecimal?_none_iff bits

/-- The candidate is the existing deterministic search result, normalized
only after its decimal-grid tie break. Zero bypasses the positive search. -/
theorem shortestDecimal?_some_iff (bits : UInt64) (out : ShortestDecimal) :
    shortestDecimal? bits = some out ↔
      let word := magnitudeBits bits
      word.toNat ≤ 0x7fefffffffffffff ∧ out.negative = (F64.ofBits bits).signBit ∧
        out.number = if word = 0 then ⟨0, 0⟩ else (Decimal.shortest word).normalize :=
  Proofs.Languages.Starlark.Binary64.shortestDecimal?_some_iff bits out

/-- Exact conversion restores the original encoding, including its zero sign. -/
theorem shortestDecimal_roundtrips {bits : UInt64} {out : ShortestDecimal}
    (selected : shortestDecimal? bits = some out) : roundSigned out.negative out.number.value = bits :=
  Proofs.Languages.Starlark.Binary64.shortestDecimal_roundtrips selected

/-- A nonzero result is normalized, globally shortest among positive decimals
that round back, and nearest among the shortest. Deterministic equal-distance
selection on the searched grid is the underlying `Decimal` even-coefficient rule. -/
theorem shortestDecimal_optimal {bits : UInt64} {out : ShortestDecimal}
    (selected : shortestDecimal? bits = some out) (nonzero : magnitudeBits bits ≠ 0) :
    let word := magnitudeBits bits
    out.number.Normalized ∧ out.number.significantDigits ≤ 17 ∧
      ∀ other : Decimal.Number, 0 < other.coefficient → roundPositive other.value = word →
        out.number.significantDigits ≤ other.significantDigits ∧
          (other.significantDigits = out.number.significantDigits →
            |Decimal.rational word - out.number.value| ≤ |Decimal.rational word - other.value|) :=
  Proofs.Languages.Starlark.Binary64.shortestDecimal_optimal selected nonzero

/-- The selected coefficient and exponent are in the domain of the checked
source literal converter; reattaching the sign restores the original word. -/
theorem shortestDecimal_literal_roundtrips {bits : UInt64} {out : ShortestDecimal}
    (selected : shortestDecimal? bits = some out) :
    (decimalToFinite? out.number.coefficient out.number.exponent).map (withSign out.negative) = some bits :=
  Proofs.Languages.Starlark.Binary64.shortestDecimal_literal_roundtrips selected

end Silmaril.Languages.Starlark.Binary64
