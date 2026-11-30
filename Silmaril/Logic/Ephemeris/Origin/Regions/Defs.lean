module

public import Silmaril.Logic.Ephemeris.Origin.Defs

/-! # Origin transport for ephemeris observations

Translate position observations at their own position epoch. The region shifts by the
same offset as the position. Earth-fixed observations concern pairwise displacements,
which are invariant under an exact common shift in the input axes.
-/

@[expose] public section
namespace Silmaril.Logic.Ephemeris

variable {A TT UT1 : Type}

/-- Express an absolute-position region in the new origin's coordinates. -/
def Region.shiftOrigin (r : Region .position) (offset : Vec3) : Region .position :=
  ⟨(fun p => p + offset) ⁻¹' r.points⟩

def ObservationAtom.shiftOrigin (offset : TT → Vec3) :
    ObservationAtom A TT UT1 → ObservationAtom A TT UT1
  | .legacy (.positionEq body tt value) => .legacy (.positionEq body tt (value - offset tt))
  | .legacy (.earthFixedLe target origin tt ut1 axis bound) =>
      .legacy (.earthFixedLe target origin tt ut1 axis bound)
  | .inRegion (.position body tt) r => .inRegion (.position body tt) (r.shiftOrigin (offset tt))
  | .inRegion (.earthFixed target origin tt ut1) r =>
      .inRegion (.earthFixed target origin tt ut1) r

end Silmaril.Logic.Ephemeris
