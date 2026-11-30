module

public import Silmaril.Logic.Ephemeris.Origin.Regions.Defs
public import Silmaril.Logic.Ephemeris.Origin.Thms
public import Silmaril.Logic.Ephemeris.Thms
import Silmaril.Proofs.Logic.Ephemeris.OriginRegions

@[expose] public section
namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments

variable {A B TT UT1 : Type}

theorem Region.shiftOrigin_closedBall (center offset : Vec3) (radius : ℝ) :
    (Region.closedBall .position center radius).shiftOrigin offset =
      Region.closedBall .position (center - offset) radius :=
  Proofs.shiftOrigin_closedBall center offset radius

theorem ObservationAtom.shiftOrigin_map (φ : ObservationAtom A TT UT1) (offset : TT → Vec3)
    (f : A → B) : (φ.shiftOrigin offset).map f = (φ.map f).shiftOrigin offset := by
  cases φ with
  | legacy a => cases a <;> rfl
  | inRegion query _ => cases query <;> rfl

theorem ObservationAtom.shiftOrigin_holds (M : Model A TT UT1) (offset : TT → Vec3)
    (φ : ObservationAtom A TT UT1) :
    (φ.shiftOrigin offset).Holds (M.shiftOrigin offset) ↔ φ.Holds M :=
  Proofs.shiftOrigin_holds M offset φ

/-- Translate the observation language forwards and reconstruct the old coordinates on models. -/
def observationOriginCorridor (A : Type) (offset : TT → Vec3) :
    observationRoom A TT UT1 ⟶ observationRoom A TT UT1 :=
  conjunctionNegation.corridor
    { sen := ObservationAtom.shiftOrigin offset
      mod := Discrete.functor fun M => Discrete.mk (M.shiftOrigin (-offset))
      sat := fun M φ => by
        change (φ.shiftOrigin offset).Holds M.as ↔ φ.Holds (M.as.shiftOrigin (-offset))
        simpa only [Model.shiftOrigin_comp, neg_add_cancel, Model.shiftOrigin_zero] using
          (ObservationAtom.shiftOrigin_holds (M.as.shiftOrigin (-offset)) offset φ) }

theorem observationOrigin_sat_iff (M : Model A TT UT1) (offset : TT → Vec3)
    (φ : ObservationSentence A TT UT1) :
    (observationRoom A TT UT1).Sat (Discrete.mk (M.shiftOrigin offset))
      ((observationOriginCorridor A offset).sen φ) ↔
      (observationRoom A TT UT1).Sat (Discrete.mk M) φ := by
  have h := (observationOriginCorridor A offset).sat (Discrete.mk (M.shiftOrigin offset)) φ
  change _ ↔ (observationRoom A TT UT1).Sat
    (Discrete.mk ((M.shiftOrigin offset).shiftOrigin (-offset))) φ at h
  rwa [Model.shiftOrigin_inverse] at h

/-- A position error and a separate origin error contribute additively to the shifted bound. -/
theorem shifted_closedBall_of_errors {p reference origin approximateOrigin : Vec3}
    {positionError originError : ℝ}
    (hp : p ∈ (Region.closedBall .position reference positionError).points)
    (ho : Geometry3.distance approximateOrigin origin ≤ originError) :
    p - approximateOrigin ∈
      (Region.closedBall .position (reference - origin) (positionError + originError)).points :=
  Geometry3.sub_error_le reference origin p approximateOrigin hp ho

end Silmaril.Logic.Ephemeris
