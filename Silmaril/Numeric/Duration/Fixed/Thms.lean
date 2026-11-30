module

public import Silmaril.Numeric.Duration.Fixed.Defs
import Silmaril.Proofs.Numeric.Duration.Fixed

public section

namespace Silmaril.Numeric.Duration.Fixed

open Timestamp (Kind TickUnit Ticks)

variable {period other target : Period} {repr otherRepr targetRepr : Representation}

theorem ofTicks_eq_ok_iff {ticks : Int} {result : Value period repr} :
    ofTicks period repr ticks = .ok result ↔ ticks = result.ticks :=
  Proofs.Numeric.Duration.Fixed.ofTicks_eq_ok_iff

theorem ofTicks_eq_outOfRange_iff {ticks : Int} :
    ofTicks period repr ticks = .error .outOfRange ↔ ¬ repr.Fits ticks :=
  Proofs.Numeric.Duration.Fixed.ofTicks_eq_outOfRange_iff

namespace Rounding

/-- Exact rounding preserves the ratio precisely when the denominator divides the numerator. -/
theorem exact_eq_some_iff {n d q : Int} (hd : 0 < d) :
    exact.round n d hd = some q ↔ n = q * d :=
  Proofs.Numeric.Duration.Fixed.round_exact_eq_some_iff hd

theorem round_exact_input {d q : Int} (hd : 0 < d) (mode : Rounding) :
    mode.round (q * d) d hd = some q :=
  Proofs.Numeric.Duration.Fixed.round_exact_input hd mode

/-- Floor is within one tick below the input, in denominator-scaled coordinates. -/
theorem floor_bounds {n d q : Int} (hd : 0 < d) (h : floor.round n d hd = some q) :
    q * d ≤ n ∧ n < q * d + d :=
  Proofs.Numeric.Duration.Fixed.round_floor_bounds hd h

/-- Ceiling is within one tick above the input, in denominator-scaled coordinates. -/
theorem ceiling_bounds {n d q : Int} (hd : 0 < d) (h : ceiling.round n d hd = some q) :
    q * d - d < n ∧ n ≤ q * d :=
  Proofs.Numeric.Duration.Fixed.round_ceiling_bounds hd h

theorem towardZero_bounds {n d q : Int} (hd : 0 < d) (h : towardZero.round n d hd = some q) :
    (0 ≤ n → q * d ≤ n ∧ n < q * d + d) ∧
      (n < 0 → q * d - d < n ∧ n ≤ q * d) :=
  Proofs.Numeric.Duration.Fixed.round_towardZero_bounds hd h

end Rounding

/-- The resulting count is representable by construction. -/
theorem quantize_eq_ok_iff {mode : Rounding} {n d : Int} (hd : 0 < d)
    {result : Value period repr} :
    quantize period repr mode n d hd = .ok result ↔ mode.round n d hd = some result.ticks :=
  Proofs.Numeric.Duration.Fixed.quantize_eq_ok_iff hd

/-- Overflow or sign refusal occurs precisely when rounding produces an inadmissible count. -/
theorem quantize_eq_outOfRange_iff {mode : Rounding} {n d : Int} (hd : 0 < d) :
    quantize period repr mode n d hd = .error .outOfRange ↔
      ∃ q, mode.round n d hd = some q ∧ ¬ repr.Fits q :=
  Proofs.Numeric.Duration.Fixed.quantize_eq_outOfRange_iff hd

theorem quantize_eq_precisionLoss_iff {mode : Rounding} {n d : Int} (hd : 0 < d) :
    quantize period repr mode n d hd = .error .precisionLoss ↔
      mode = .exact ∧ n % d ≠ 0 :=
  Proofs.Numeric.Duration.Fixed.quantize_eq_precisionLoss_iff hd

theorem quantize_exact_eq_outOfRange_iff {n d : Int} (hd : 0 < d) :
    quantize period repr .exact n d hd = .error .outOfRange ↔
      ∃ q, n = q * d ∧ ¬ repr.Fits q := by
  simp only [quantize_eq_outOfRange_iff, Rounding.exact_eq_some_iff]

namespace Value

theorem convert_exact_eq_ok_iff {value : Value period repr} {result : Value target targetRepr} :
    value.convert target targetRepr .exact = .ok result ↔ value.SameDuration result :=
  Proofs.Numeric.Duration.Fixed.convert_exact_eq_ok_iff

/-- Exact composition preserves the sum of the rational nanosecond denotations. -/
theorem compose_exact_eq_ok_iff {left : Value period repr} {right : Value other otherRepr}
    {result : Value target targetRepr} :
    left.compose right target targetRepr .exact = .ok result ↔
      (left.scaled * other.denominator + right.scaled * period.denominator) * target.denominator =
        result.scaled * (period.denominator * other.denominator) :=
  Proofs.Numeric.Duration.Fixed.compose_exact_eq_ok_iff

theorem convert_exact_roundtrip {value : Value period repr} {result : Value target targetRepr}
    (h : value.convert target targetRepr .exact = .ok result) :
    result.convert period repr .exact = .ok value :=
  convert_exact_eq_ok_iff.mpr (convert_exact_eq_ok_iff.mp h).symm

/-- Successful exact conversions agree with conversion directly to the final representation. -/
theorem convert_exact_compose {left : Value period repr} {middle : Value other otherRepr}
    {right : Value target targetRepr} (first : left.convert other otherRepr .exact = .ok middle)
    (second : middle.convert target targetRepr .exact = .ok right) :
    left.convert target targetRepr .exact = .ok right :=
  convert_exact_eq_ok_iff.mpr (Proofs.Numeric.Duration.Fixed.sameDuration_trans
    (convert_exact_eq_ok_iff.mp first) (convert_exact_eq_ok_iff.mp second))

/-- Every rounding policy agrees with checked addition when all three periods coincide. -/
theorem compose_same_period (left right : Value period repr) (mode : Rounding) :
    left.compose right period repr mode = left.add right :=
  Proofs.Numeric.Duration.Fixed.compose_same_period left right mode

theorem add_eq_ok_iff {left right result : Value period repr} :
    left.add right = .ok result ↔ left.ticks + right.ticks = result.ticks :=
  ofTicks_eq_ok_iff

theorem add_eq_outOfRange_iff {left right : Value period repr} :
    left.add right = .error .outOfRange ↔ ¬ repr.Fits (left.ticks + right.ticks) :=
  ofTicks_eq_outOfRange_iff

/-- Associativity holds for both parenthesizations when both intermediate sums fit. -/
theorem add_assoc_of_success {a b c ab bc result : Value period repr}
    (hab : a.add b = .ok ab) (hbc : b.add c = .ok bc) (hleft : ab.add c = .ok result) :
    a.add bc = .ok result :=
  Proofs.Numeric.Duration.Fixed.add_assoc_of_success hab hbc hleft

end Value

theorem between_exact_eq_ok_iff {kind : Kind} {startUnit stopUnit : TickUnit}
    {start : Ticks kind startUnit} {stop : Ticks kind stopUnit} {result : Value period repr} :
    between start stop period repr .exact = .ok result ↔
      (stop.denote.ticks - start.denote.ticks) * period.denominator = result.scaled :=
  (quantize_eq_ok_iff period.numerator_pos).trans (Rounding.exact_eq_some_iff period.numerator_pos)

end Silmaril.Numeric.Duration.Fixed
