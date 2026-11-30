module

public import Silmaril.Logic.Ephemeris.Thms

/-! Checked examples with an extensible solar catalogue and Sun-free geocentric signatures. -/

namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution

private inductive SatelliteId where
  | station | navigation

variable {TT UT1 : Type}

example {Body : Type} (position : Body → TT → EuclideanSpace ℝ (Fin 3))
    (orient : TT → UT1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Model Body TT UT1 :=
  ⟨fun body tt => (position body tt).ofLp,
    fun tt ut1 v => (orient tt ut1 (WithLp.toLp 2 v)).ofLp⟩

example (M : Model (solarSystem SatelliteId).Body TT UT1) (tt : TT) (ut1 : UT1)
    (center : Vec3) (radius : ℝ) :
    (observationRoom (solarSystem SatelliteId).Body TT UT1).Sat (Discrete.mk M)
      (.conj
        (.atom (.inRegion (.position (some (.inl .jupiter)) tt) ⟨{center}⟩))
        (.atom (.inRegion (Observation.geocentric (solarSystem SatelliteId)
          (.inr .station) tt ut1) (Region.closedBall .earthFixed center radius)))) ↔
      M.position (some (.inl .jupiter)) tt = center ∧
        dist (WithLp.toLp 2 (M.earthFixedDisplacement (some (.inr .station)) none tt ut1))
          (WithLp.toLp 2 center) ≤ radius :=
  Iff.rfl

example (tt : TT) (ut1 : UT1) :
    (Observation.geocentric earthMoon () tt ut1).map
        (EarthSignature.bodyMap (includeEarthMoon SatelliteId ≫ includeMoonSatellites SatelliteId)) =
      Observation.geocentric (solarSystem SatelliteId) (.inl .moon) tt ut1 :=
  Observation.map_geocentric _ () tt ut1

example {Id : Type} (earthPosition : TT → Vec3)
    (relative : (earthMoonSatellites Id).Target → TT → Vec3) (orient : TT → UT1 → Vec3 → Vec3)
    (id : Id) (tt : TT) (ut1 : UT1) :
    (Observation.geocentric (earthSatellites Id) id tt ut1).value
      ((Model.ofEarthRelative earthPosition relative orient).reduct
        (EarthSignature.bodyMap (includeEarthSatellites Id))) =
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
    (esRoom TT UT1).Entails Γ φ ↔ (observationRoom (solarSystem SatelliteId).Body TT UT1).Entails
      ((extendCorridor TT UT1 ≫ solarEmbedding SatelliteId TT UT1).sen '' Γ)
      ((extendCorridor TT UT1 ≫ solarEmbedding SatelliteId TT UT1).sen φ) :=
  Corridor.entails_map_iff _ ((extension_modelExpansive TT UT1).comp
    (solarEmbedding_modelExpansive SatelliteId TT UT1)) Γ φ

end Silmaril.Logic.Ephemeris
