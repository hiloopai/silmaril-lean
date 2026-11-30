module

public import Silmaril.Logic.Ephemeris.Thms

/-! Checked examples with an extensible solar catalogue and Sun-free geocentric signatures. -/

namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution

private inductive SatelliteId where
  | station | navigation

variable {TT UT1 : Type}

example (M : Model (solarSystem SatelliteId).Body TT UT1) (tt : TT) (ut1 : UT1)
    (position : Vec3) (bound : ℝ) :
    (room (solarSystem SatelliteId).Body TT UT1).Sat (Discrete.mk M)
      (.conj (.atom (.positionEq (some (.inl .jupiter)) tt position))
        (.atom (.earthFixedLe (some (.inr .station)) (solarSystem SatelliteId).earth tt ut1 0 bound))) ↔
      M.position (some (.inl .jupiter)) tt = position ∧
        M.earthFixedDisplacement (some (.inr .station)) none tt ut1 0 ≤ bound :=
  Iff.rfl

example (tt : TT) (ut1 : UT1) (bound : ℝ) :
    (((earthInstitution TT UT1).map (includeEarthMoon SatelliteId ≫
      includeMoonSatellites SatelliteId)).sen
        (.atom (.earthFixedLe (some ()) earthMoon.earth tt ut1 0 bound))) =
      .atom (.earthFixedLe (some (.inl .moon)) (solarSystem SatelliteId).earth tt ut1 0 bound) :=
  rfl

example {Id : Type} (earthPosition : TT → Vec3)
    (relative : (earthMoonSatellites Id).Target → TT → Vec3) (orient : TT → UT1 → Vec3 → Vec3)
    (id : Id) (tt : TT) (ut1 : UT1) :
    ((Model.ofEarthRelative earthPosition relative orient).reduct
      (EarthSignature.bodyMap (includeEarthSatellites Id))).earthFixedDisplacement
        (some id) (earthSatellites Id).earth tt ut1 =
      orient tt ut1 (relative (.inr id) tt) := by
  rw [Model.reduct_ofEarthRelative]
  exact Model.ofEarthRelative_earthFixed earthPosition _ orient id tt ut1

example (Γ : Set ((earthInstitution TT UT1).obj earthMoon).Sen)
    (φ : ((earthInstitution TT UT1).obj earthMoon).Sen) :
    ((earthInstitution TT UT1).obj earthMoon).Entails Γ φ ↔
      ((earthInstitution TT UT1).obj (earthMoonSatellites SatelliteId)).Entails
        (((earthInstitution TT UT1).map (includeEarthMoon SatelliteId)).sen '' Γ)
        (((earthInstitution TT UT1).map (includeEarthMoon SatelliteId)).sen φ) :=
  Corridor.entails_map_iff _ (earthInstitution_modelExpansive _) Γ φ

example (Γ : Set (esRoom TT UT1).Sen) (φ : (esRoom TT UT1).Sen) :
    (esRoom TT UT1).Entails Γ φ ↔ (room (solarSystem SatelliteId).Body TT UT1).Entails
      ((extendCorridor TT UT1 ≫ solarEmbedding SatelliteId TT UT1).sen '' Γ)
      ((extendCorridor TT UT1 ≫ solarEmbedding SatelliteId TT UT1).sen φ) :=
  Corridor.entails_map_iff _ ((extension_modelExpansive TT UT1).comp
    (solarEmbedding_modelExpansive SatelliteId TT UT1)) Γ φ

end Silmaril.Logic.Ephemeris
