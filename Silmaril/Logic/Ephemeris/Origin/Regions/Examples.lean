module

public import Silmaril.Logic.Ephemeris.Origin.Regions.Thms

namespace Silmaril.Logic.Ephemeris

variable {Extra TT UT1 : Type}

example (M : Model (sunAnchored Extra).Body TT UT1) (body : (sunAnchored Extra).Body)
    (t : TT) (center : Vec3) (radius : ℝ) :
    (ObservationAtom.inRegion (TT := TT) (UT1 := UT1) (.position body t)
        (Region.closedBall .position center radius)).shiftOrigin
        (M.position (sunAnchored Extra).origin) =
      .inRegion (.position body t)
        (Region.closedBall .position (center - M.position (sunAnchored Extra).origin t) radius) :=
  congrArg (ObservationAtom.inRegion (.position body t)) (Region.shiftOrigin_closedBall ..)

end Silmaril.Logic.Ephemeris
