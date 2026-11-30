module

import Silmaril.Science.Astronomy.Catalogue.Fundamental.Thms

namespace Silmaril.Science.Astronomy.Catalogue.Fundamental

-- Catalogue number 1 in I/143 fk4_1950.dat, first record, bytes 28–39,
-- 61–68, 97–109 and 129–135. See the source pins in the project note.
private def fk4Place : Astrometry .fk4 .b1950 .b1950 where
  ra := ⟨0, 5, 47841⟩
  dec := ⟨false, 28, 48, 5212, by decide⟩
  raProperMotion := ⟨1.038⟩
  decArcsecondsPerCentury := -15.83

-- Same catalogue number in I/149A catalog, first record, bytes 6–46.
private def fk5J2000Place : Astrometry .fk5 .j2000 .j2000 where
  ra := ⟨0, 8, 23265⟩
  dec := ⟨false, 29, 5, 2558, by decide⟩
  raProperMotion := ⟨1.039⟩
  decArcsecondsPerCentury := -16.33

-- The B1950 columns of that same I/149A record, bytes 48–88.
private def fk5B1950Place : Astrometry .fk5 .b1950 .b1950 where
  ra := ⟨0, 5, 47877⟩
  dec := ⟨false, 28, 48, 5196, by decide⟩
  raProperMotion := ⟨1.036⟩
  decArcsecondsPerCentury := -16.33

example : fk4Place.toAngular.raArcseconds = 5217.615 := by decide +kernel
example : fk5J2000Place.toAngular.raArcseconds = 7548.975 := by decide +kernel
example : fk5B1950Place.toAngular.raArcseconds = 5218.155 := by decide +kernel

-- Differences of independently tabulated B1950 coordinates at printed precision.
example : fk5B1950Place.toAngular.raArcseconds - fk4Place.toAngular.raArcseconds = 0.540 := by
  decide +kernel

example : fk5B1950Place.toAngular.decArcseconds - fk4Place.toAngular.decArcseconds = -0.16 := by
  decide +kernel

example : fk5J2000Place.toAngular.raProperMotion.arcseconds = 15.585 := by decide +kernel

example : ReferenceSystem.properMotionCentury .fk4 = .tropical ∧
    ReferenceSystem.properMotionCentury .fk5 = .julian := by decide

-- A shared equinox and catalogue epoch cannot coerce an FK5 result into FK4.
example : True := by
  fail_if_success
    have : AngularAstrometry .fk4 .b1950 .b1950 := fk5B1950Place.toAngular
  trivial

example : (RightAscension.mk 23 59 59999).arcseconds = 1295999.985 := by decide +kernel
example : (Declination.mk true 0 0 1 (by decide)).arcseconds = -0.01 := by decide +kernel
example : (Declination.mk false 90 0 0 (by decide)).arcseconds = 324000 := by decide +kernel

end Silmaril.Science.Astronomy.Catalogue.Fundamental
