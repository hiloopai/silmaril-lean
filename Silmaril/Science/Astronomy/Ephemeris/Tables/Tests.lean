module

import Silmaril.Science.Astronomy.Ephemeris.Tables.Thms
meta import Silmaril.Science.Astronomy.Ephemeris.Tables.Defs
import Mathlib.Tactic.NormNum

namespace Silmaril.Science.Astronomy.Ephemeris.Tables.Tests

-- Maskelyne, January 1767, p. 2. January 1 is Thursday and January 2 is Friday.
private def january1_1767 : Maskelyne1767.Row where
  label := ⟨1, 4, by decide, by decide⟩
  rightAscension := ⟨18, 47, 42⟩
  declination := ⟨23, 1, 6, by decide⟩
  equationAddSeconds := 4 * 60 + 7

private def january2_1767 : Maskelyne1767.Row where
  label := ⟨2, 5, by decide, by decide⟩
  rightAscension := ⟨18, 52, 7⟩
  declination := ⟨22, 55, 50, by decide⟩
  equationAddSeconds := 4 * 60 + 35

private def printedInterval : Maskelyne1767.EquationInterval where
  earlier := january1_1767
  later := january2_1767
  consecutive := by decide +kernel
  differenceSeconds := 28
  difference_agrees := by decide +kernel

#guard january1_1767.gregorianDay? = some (-74144)
#guard january2_1767.gregorianDay? = some (-74143)

#guard ({ january1_1767 with label := ⟨1, 5, by decide, by decide⟩ }).gregorianDay? = none

example : january1_1767.rightAscension.arcseconds = 1014930 := by decide +kernel
example : january1_1767.declination.arcseconds = -82866 := by decide +kernel

private noncomputable def halfway : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2, by constructor <;> norm_num⟩

example : printedInterval.interpolate halfway = 261 := by
  norm_num [Maskelyne1767.EquationInterval.interpolate, halfway, printedInterval, january1_1767]

-- A hypothetical reference with endpoint errors of 1/4 and 1/2 time seconds
-- attains the weighted error bound at half an apparent day.
example : |printedInterval.interpolate halfway - (261 + 3 / 8)| ≤ 3 / 8 := by
  have bound := printedInterval.interpolate_error_le halfway
    (earlier := 247 + 1 / 4) (later := 275 + 1 / 2) (earlierError := 1 / 4) (laterError := 1 / 2)
    (by norm_num [printedInterval, january1_1767]) (by norm_num [printedInterval, january2_1767])
  norm_num [halfway] at bound ⊢
  exact bound

-- USNO, January 1912, p. 3 (table II), Monday January 1.
private def january1_1912 : USNO1912.Row where
  label := ⟨1, 1, by decide, by decide⟩
  apparentRightAscension := ⟨18, 42, 2078⟩
  apparentDeclination := ⟨23, 5, 443, by decide⟩
  raMillisecondDifferencePerHour := 11049
  decCentiArcsecondDifferencePerHour := 1118
  equationSubtractCentiseconds := 19324
  equationMillisecondDifferencePerHour := 1193
  meanSunRightAscension := ⟨18, 39, 754⟩

#guard january1_1912.gregorianDay? = some (-21185)
example : january1_1912.apparentRightAscension.arcseconds = 10101117 / 10 := by decide +kernel
example : january1_1912.apparentDeclination.arcseconds = -831443 / 10 := by decide +kernel
example : Maskelyne1767.noon ≠ USNO1912.noon := by decide +kernel

-- The last table II row prints Thursday, January 32. Keep the label in the
-- schema and exercise only the literal date projection here.
#guard (⟨32, 4, by decide, by decide⟩ : JanuaryLabel 32).gregorianDay? 1912 = none

end Silmaril.Science.Astronomy.Ephemeris.Tables.Tests
