module

public import Silmaril.Logic.Ephemeris.Thms

/-! Checked region observations and Euclidean adapter examples. -/

namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution

private inductive SatelliteId where
  | station | navigation

variable {TT UT1 : Type}

example {Body : Type} (position : Body → TT → Geometry3.Euclidean3)
    (orient : TT → UT1 → Geometry3.Euclidean3 → Geometry3.Euclidean3) :
    Model Body TT UT1 :=
  ⟨fun body tt => Geometry3.ofEuclidean (position body tt),
    fun tt ut1 v => Geometry3.ofEuclidean (orient tt ut1 (Geometry3.toEuclidean v))⟩

example (M : Model (solarSystem SatelliteId).Body TT UT1) (tt : TT) (ut1 : UT1)
    (center : Vec3) (radius : ℝ) :
    (observationRoom (solarSystem SatelliteId).Body TT UT1).Sat (Discrete.mk M)
      (.conj
        (.atom (.inRegion (.position (some (.inl .jupiter)) tt) ⟨{center}⟩))
        (.atom (.inRegion (Observation.geocentric (solarSystem SatelliteId)
          (.inr .station) tt ut1) (Region.closedBall .earthFixed center radius)))) ↔
      M.position (some (.inl .jupiter)) tt = center ∧
        Geometry3.distance (M.earthFixedDisplacement (some (.inr .station)) none tt ut1)
          center ≤ radius :=
  Iff.rfl

example (tt : TT) (ut1 : UT1) :
    (Observation.geocentric earthMoon () tt ut1).map
        (EarthSignature.bodyMap (includeEarthMoon SatelliteId ≫ includeMoonSatellites SatelliteId)) =
      Observation.geocentric (solarSystem SatelliteId) (.inl .moon) tt ut1 :=
  Observation.map_geocentric _ () tt ut1

example (Γ : Set ((earthObservationInstitution TT UT1).obj earthMoon).Sen)
    (φ : ((earthObservationInstitution TT UT1).obj earthMoon).Sen) :
    ((earthObservationInstitution TT UT1).obj earthMoon).Entails Γ φ ↔
      ((earthObservationInstitution TT UT1).obj (earthMoonSatellites SatelliteId)).Entails
        (((earthObservationInstitution TT UT1).map (includeEarthMoon SatelliteId)).sen '' Γ)
        (((earthObservationInstitution TT UT1).map (includeEarthMoon SatelliteId)).sen φ) :=
  Corridor.entails_map_iff _ (earthObservationInstitution_modelExpansive _) Γ φ

end Silmaril.Logic.Ephemeris
