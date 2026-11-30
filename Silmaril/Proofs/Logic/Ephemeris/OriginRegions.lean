module

public import Silmaril.Logic.Ephemeris.Origin.Regions.Defs
public import Silmaril.Logic.Ephemeris.Origin.Thms

@[expose] public section
namespace Silmaril.Logic.Ephemeris.Proofs

variable {A TT UT1 : Type}

theorem shiftOrigin_closedBall (center offset : Vec3) (radius : ℝ) :
    (Region.closedBall .position center radius).shiftOrigin offset =
      Region.closedBall .position (center - offset) radius := by
  apply congrArg Region.mk
  ext p
  change Geometry3.distance (p + offset) center ≤ radius ↔
    Geometry3.distance p (center - offset) ≤ radius
  have h := Geometry3.distance_add_right p (center - offset) offset
  rw [sub_add_cancel] at h
  rw [h]

theorem shiftOrigin_holds (M : Model A TT UT1) (offset : TT → Vec3)
    (φ : ObservationAtom A TT UT1) :
    (φ.shiftOrigin offset).Holds (M.shiftOrigin offset) ↔ φ.Holds M := by
  cases φ with
  | legacy a =>
    cases a with
    | positionEq body t value =>
      change M.position body t - offset t = value - offset t ↔ M.position body t = value
      exact sub_left_inj
    | earthFixedLe target origin t u axis bound =>
      change (M.shiftOrigin offset).earthFixedDisplacement target origin t u axis ≤ bound ↔
        M.earthFixedDisplacement target origin t u axis ≤ bound
      rw [M.shiftOrigin_earthFixed]
  | inRegion query r =>
    cases query with
    | position body t =>
      change M.position body t - offset t + offset t ∈ r.points ↔ M.position body t ∈ r.points
      rw [sub_add_cancel]
    | earthFixed target origin t u =>
      change (M.shiftOrigin offset).earthFixedDisplacement target origin t u ∈ r.points ↔
        M.earthFixedDisplacement target origin t u ∈ r.points
      rw [M.shiftOrigin_earthFixed]

end Silmaril.Logic.Ephemeris.Proofs
