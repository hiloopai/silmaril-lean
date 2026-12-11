module

public import Silmaril.Numeric.Ieee754.Integers.Thms
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms

/-! # Integer exactness witnessed by a packed interchange word -/

public section

namespace Silmaril.Numeric.Ieee754.Binary

variable {F : Std.Interchange}

/-- Exactness is equivalent to the existence of a finite encoding. For zero,
the witness has positive sign. No relation between precision and emax is required. -/
theorem integerExact_iff_exists (z : ℤ) :
    F.fmt.IntegerExact z ↔ ∃ x : Binary F, x.datum = .fin (decide (z < 0)) z.natAbs :=
  ⟨fun h => ⟨_, (ofRatWith_integer .nearestTiesToEven h).1⟩,
    fun ⟨_, h⟩ => Precision.datum_finite h⟩

/-- In every direction the decoded value alone detects exact integer conversion. -/
theorem integerExact_iff_datum (m : RoundingMode) (z : ℤ) :
    F.fmt.IntegerExact z ↔ (ofRatWith (F := F) m z).value.datum =
      .fin (decide (z < 0)) z.natAbs :=
  ⟨fun h => (ofRatWith_integer m h).1, fun h => Precision.datum_finite h⟩

end Silmaril.Numeric.Ieee754.Binary
