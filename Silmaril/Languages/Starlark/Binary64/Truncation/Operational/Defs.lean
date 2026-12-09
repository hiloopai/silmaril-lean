module

public import Silmaril.Languages.Starlark.Binary64.Truncation.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Binary64

/-- The magnitude of the result selects the unit interval containing the
input magnitude. Its sign follows the input, with only one integer zero. -/
def UnitsTruncateTo (units integer : Int) : Prop :=
  ∃ magnitude : Nat, magnitude * 2 ^ 1074 ≤ units.natAbs ∧
    units.natAbs < (magnitude + 1) * 2 ^ 1074 ∧
    integer = signedUnits (decide (units < 0)) magnitude

inductive TruncatesInt (bits : UInt64) : Except TruncationError Int → Prop where
  | finite {units integer : Int} :
      Decodes bits (.finite units) → UnitsTruncateTo units integer → TruncatesInt bits (.ok integer)
  | negativeInfinity : Decodes bits .negativeInfinity → TruncatesInt bits (.error .infinity)
  | positiveInfinity : Decodes bits .positiveInfinity → TruncatesInt bits (.error .infinity)
  | nan : Decodes bits .nan → TruncatesInt bits (.error .nan)

end Silmaril.Languages.Starlark.Binary64
