module

public import Silmaril.Science.Astronomy.Solar.Defs
import Silmaril.Proofs.Science.Astronomy.Solar.Orbit
import Silmaril.Proofs.Science.Astronomy.Solar.Propagation
import Mathlib.Tactic.Linarith

public noncomputable section

namespace Silmaril.Proofs.Science.Astronomy.Solar

open Silmaril.Science.Astronomy Silmaril.Science.Astronomy.Solar

theorem position_unit (tt : Epoch .tt) (ut1 : Epoch .ut1) (site : Site) :
    ‖(position tt ut1 site).ecliptic‖ = 1 ∧
      ‖(position tt ut1 site).equatorial‖ = 1 ∧ ‖(position tt ut1 site).horizontal‖ = 1 := by
  simp [position, horizonDirection_norm, meridianDirection_norm, equatorialDirection_norm,
    eclipticDirection_unit]

theorem position_horizontal_bound (tt tt' : Epoch .tt) (ut1 ut1' : Epoch .ut1) (site site' : Site)
    (ht : |ttCenturies tt| ≤ 2) (ht' : |ttCenturies tt'| ≤ 2) :
    ‖(position tt ut1 site).horizontal - (position tt' ut1' site').horizontal‖ ≤
      circularDistance (lowOrderOrbit tt).geometricLongitudeRadians
          (lowOrderOrbit tt').geometricLongitudeRadians +
        aberrationAtOneAU * |(lowOrderOrbit tt).radiusAU - (lowOrderOrbit tt').radiusAU| / (0.98 : ℝ) ^ 2 +
        circularDistance (meanObliquity tt) (meanObliquity tt') +
        circularDistance (localSidereal tt ut1 site.eastLongitudeRadians)
          (localSidereal tt' ut1' site'.eastLongitudeRadians) +
        circularDistance site.latitudeRadians site'.latitudeRadians := by
  let p := position tt ut1 site
  let q := position tt' ut1' site'
  let mp := meridianDirection p.localSiderealRadians p.equatorial
  let mq := meridianDirection q.localSiderealRadians q.equatorial
  have hq := position_unit tt' ut1' site'
  have hmq : ‖mq‖ = 1 := (meridianDirection_norm ..).trans hq.2.1
  have hecl : ‖p.ecliptic - q.ecliptic‖ ≤
      circularDistance (lowOrderOrbit tt).geometricLongitudeRadians
          (lowOrderOrbit tt').geometricLongitudeRadians +
        aberrationAtOneAU * |(lowOrderOrbit tt).radiusAU - (lowOrderOrbit tt').radiusAU| / (0.98 : ℝ) ^ 2 := by
    change ‖eclipticDirection (lowOrderOrbit tt).correctedLongitude -
      eclipticDirection (lowOrderOrbit tt').correctedLongitude‖ ≤ _
    rw [eclipticDirection_distance]
    exact correctedLongitude_bound _ _ (by norm_num)
      (lowOrderOrbit_radius_bounds tt ht).1 (lowOrderOrbit_radius_bounds tt' ht').1
  have heq := equatorialDirection_bound (meanObliquity tt) (meanObliquity tt') p.ecliptic q.ecliptic
  have hmer := meridianDirection_bound p.localSiderealRadians q.localSiderealRadians
    p.equatorial q.equatorial
  have hhor := horizonDirection_bound site.latitudeRadians site'.latitudeRadians mp mq
  have hh : ‖p.horizontal - q.horizontal‖ ≤
      ‖mp - mq‖ + circularDistance site.latitudeRadians site'.latitudeRadians := by
    change ‖horizonDirection site.latitudeRadians mp - horizonDirection site'.latitudeRadians mq‖ ≤ _
    rwa [hmq, mul_one] at hhor
  have hm : ‖mp - mq‖ ≤ ‖p.equatorial - q.equatorial‖ +
      circularDistance p.localSiderealRadians q.localSiderealRadians := by
    have h : ‖q.equatorial‖ = 1 := hq.2.1
    simpa only [h, mul_one] using hmer
  have he : ‖p.equatorial - q.equatorial‖ ≤
      ‖p.ecliptic - q.ecliptic‖ + circularDistance (meanObliquity tt) (meanObliquity tt') := by
    have h : ‖q.ecliptic‖ = 1 := hq.1
    change ‖equatorialDirection (meanObliquity tt) p.ecliptic -
      equatorialDirection (meanObliquity tt') q.ecliptic‖ ≤ _
    rwa [h, mul_one] at heq
  change ‖p.horizontal - q.horizontal‖ ≤
      _ + _ + _ + circularDistance p.localSiderealRadians q.localSiderealRadians + _
  linarith only [hecl, he, hm, hh]

end Silmaril.Proofs.Science.Astronomy.Solar
