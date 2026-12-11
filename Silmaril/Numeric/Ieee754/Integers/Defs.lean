module

public import Silmaril.Numeric.Ieee754.Std.Format

/-! # Finite integer representability in the standard binary format -/

@[expose] public section

namespace Silmaril.Numeric.Ieee754.Std.BinFormat

/-- The precision grid has no upper cutoff. Impose the finite magnitude bound as well. -/
def IntegerExact (f : BinFormat) (z : ℤ) : Prop :=
  f.grid.Rep (z.natAbs : ℚ) ∧ (z.natAbs : ℚ) ≤ f.maxFinite

/-- Exact storage with unit steps available in both directions. -/
def IntegerSafe (f : BinFormat) (z : ℤ) : Prop :=
  f.IntegerExact z ∧ f.IntegerExact (z - 1) ∧ f.IntegerExact (z + 1)

end Silmaril.Numeric.Ieee754.Std.BinFormat
