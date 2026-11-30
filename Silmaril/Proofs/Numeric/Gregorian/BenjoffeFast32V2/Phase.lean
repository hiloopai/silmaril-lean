module

public import Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Defs
import Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2.Calendar

/-! The 1,461 reverse-day residues each give one interval of admissible phases. -/

public section

namespace Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.BenjoffeFast32V2
open Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Internal

private def julLower : Profile → Int
  | .a => 528864132
  | .b => 3161248
  | .c => 29142231

private def julUpper : Profile → Int
  | .a => 736653963
  | .b => 1163074580
  | .c => 1146194162

theorem reverse_bounds (p : Profile) {day : Int} (h : p.DayRange day) :
    0 < p.dayShift - day ∧ p.dayShift - day ≤ 1163050697 := by
  obtain ⟨lo, hi⟩ := h
  cases p <;> dsimp [Profile.dayShift, Profile.eras, Profile.lower, Profile.upper] at * <;> omega

private def padded (rev : Int) : Int :=
  let c := 4 * rev / 146097
  rev + c - c / 4

private theorem padded_mono {x y : Int} (h : x ≤ y) : padded x ≤ padded y := by
  have hc := Int.ediv_le_ediv (by decide : (0 : Int) < 146097)
    (show 4 * x ≤ 4 * y by omega)
  dsimp only [padded]
  omega

private theorem julian_bounds (p : Profile) {day : Int} (h : p.DayRange day) :
    julLower p ≤ julian (p.dayShift - day) ∧ julian (p.dayShift - day) ≤ julUpper p := by
  obtain ⟨revPos, revMax⟩ := reverse_bounds p h
  have eq : julian (p.dayShift - day) = padded (p.dayShift - day) :=
    julian_eq (Int.le_of_lt revPos) revMax
  have lo : padded (p.dayShift - p.upper) = julLower p := by cases p <;> decide
  have hi : padded (p.dayShift - p.lower) = julUpper p := by cases p <;> decide
  obtain ⟨hl, hu⟩ := h
  rw [eq, ← lo, ← hi]
  exact ⟨padded_mono (by omega), padded_mono (by omega)⟩

/-- The negative reciprocal gives the reversed year minus one. Its error is
79 in the product with 1461; the bound keeps that error below one residue bin. -/
theorem high_year {jul : Int} (lo : 0 < jul) (hi : jul ≤ 1163074580) :
    yearProduct jul / 4294967296 = -(4 * jul / 1461) - 1 := by
  let q := (4 * jul) / 1461
  let r := (4 * jul) % 1461
  have hr : 0 ≤ r ∧ r < 1461 := by dsimp [r]; omega
  have error : 0 < 79 * jul ∧ 79 * jul < 137438953472 := by omega
  have product : 1461 * (376287347 * jul) =
      137438953472 * (1461 * q + r) + 79 * jul := by
    dsimp only [q, r]
    omega
  have floor : -(376287347 * jul) / 137438953472 = -q - 1 := by
    rw [Int.ediv_eq_iff_of_pos (by decide : (0 : Int) < 137438953472)]
    omega
  change (jul * (-376287347) / 32) / 4294967296 = -q - 1
  omega

private def phasePart (p : Profile) (r q : Int) : Int :=
  let low := (-376287347 * r - 79 * q) / 32 - 4294967296 * (forwardYear r - 4)
  low * p.yearPartMul / 4294967296

private def fields (p : Profile) (r part : Int) : Int × Int × Int :=
  let numerator := packed p (forwardYear r - 4) part
  (if bump p part then 1 else 0, numerator / p.monthSize,
    numerator % p.monthSize * p.dayMul / 4294967296 + 1)

private def expected (r : Int) : Int × Int × Int :=
  (civilBump r, civilMonth r, civilDay r)

private def firstBlock (p : Profile) (r : Int) : Int := (julLower p - r + 1460) / 1461

private def lastBlock (p : Profile) (r : Int) : Int := (julUpper p - r) / 1461

private def checkResidue (p : Profile) (n : Nat) : Bool :=
  let r : Int := n
  decide (fields p r (phasePart p r (firstBlock p r)) = expected r ∧
    fields p r (phasePart p r (lastBlock p r)) = expected r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checkAll (p : Profile) : (List.range 1461).all (checkResidue p) = true := by
  cases p <;> decide +kernel

private theorem phasePart_decreasing (p : Profile) (r : Int) {x y : Int} (h : x ≤ y) :
    phasePart p r y ≤ phasePart p r x := by
  have mulPos : 0 ≤ p.yearPartMul := by cases p <;> decide
  have hdiv := Int.ediv_le_ediv (by decide : (0 : Int) < 32)
    (show -376287347 * r - 79 * y ≤ -376287347 * r - 79 * x by omega)
  unfold phasePart
  exact Int.ediv_le_ediv (by decide) (Int.mul_le_mul_of_nonneg_right (by omega) mulPos)

private theorem fields_between (p : Profile) (r l x u : Int) (hl : l ≤ x) (hu : x ≤ u)
    (left : fields p r l = fields p r u) : fields p r x = fields p r l := by
  unfold fields at left ⊢
  simp only [Prod.mk.injEq] at left ⊢
  have bumps : bump p l = bump p u := by
    cases bl : bump p l <;> cases bu : bump p u <;> simp_all
  have middle : bump p x = bump p l := by
    by_cases h : 10 * p.monthSize < l
    · simp [bump, h, show 10 * p.monthSize < x by omega]
    · have h' : ¬ 10 * p.monthSize < u := by simpa [bump, h] using bumps.symm
      simp [bump, h, show ¬ 10 * p.monthSize < x by omega]
  have ord : packed p (forwardYear r - 4) l ≤ packed p (forwardYear r - 4) x ∧
      packed p (forwardYear r - 4) x ≤ packed p (forwardYear r - 4) u := by
    simp only [packed, middle, ← bumps]
    omega
  have mpos : 0 < p.monthSize := by cases p <;> decide
  have month : packed p (forwardYear r - 4) x / p.monthSize =
      packed p (forwardYear r - 4) l / p.monthSize := by
    have ml := Int.ediv_le_ediv mpos ord.1
    have mu := Int.ediv_le_ediv mpos ord.2
    have := left.2.1
    omega
  have remOrd : packed p (forwardYear r - 4) l % p.monthSize ≤
      packed p (forwardYear r - 4) x % p.monthSize ∧
      packed p (forwardYear r - 4) x % p.monthSize ≤
        packed p (forwardYear r - 4) u % p.monthSize := by
    simp only [Int.emod_def, month, ← left.2.1]
    omega
  have dpos : 0 ≤ p.dayMul := by cases p <;> decide
  have dl := Int.ediv_le_ediv (by decide : (0 : Int) < 4294967296)
    (Int.mul_le_mul_of_nonneg_right remOrd.1 dpos)
  have du := Int.ediv_le_ediv (by decide : (0 : Int) < 4294967296)
    (Int.mul_le_mul_of_nonneg_right remOrd.2 dpos)
  refine ⟨by rw [middle], month, ?_⟩
  have := left.2.2
  omega

theorem decode_exact (p : Profile) {day : Int} (h : p.DayRange day) :
    decode p day = CivilDate.ofEpochDay day := by
  let j := julian (p.dayShift - day)
  let q := j / 1461
  let r := j % 1461
  let y := yearProduct j / 4294967296
  have jr : 0 ≤ r ∧ r < 1461 := by dsimp [r]; omega
  obtain ⟨jl, ju⟩ := julian_bounds p h
  have lo : 0 < j := by
    have : 0 < julLower p := by cases p <;> decide
    exact Int.lt_of_lt_of_le this jl
  have hi : j ≤ 1163074580 := by
    have : julUpper p ≤ 1163074580 := by cases p <;> decide
    exact Int.le_trans ju this
  have high : y = -4 * q + (forwardYear r - 4) := by
    rw [show y = yearProduct j / 4294967296 from rfl, high_year lo hi]
    dsimp only [q, r, forwardYear]
    omega
  have phase : yearPart p (yearProduct j) = phasePart p r q := by
    unfold yearPart phasePart
    congr 1
    congr 1
    rw [u32, Int.emod_def, show yearProduct j / 4294967296 = y from rfl, high]
    change j * (-376287347) / 32 -
      4294967296 * (-4 * q + (forwardYear r - 4)) =
      (-376287347 * r - 79 * q) / 32 - 4294967296 * (forwardYear r - 4)
    dsimp only [q, r]
    omega
  have first : firstBlock p r ≤ q := by
    change julLower p ≤ j at jl
    dsimp only [firstBlock, q, r]
    omega
  have last : q ≤ lastBlock p r := by
    change j ≤ julUpper p at ju
    dsimp only [lastBlock, q, r]
    omega
  have mem : r.toNat ∈ List.range 1461 := by simp [List.mem_range]; omega
  have checked := List.all_eq_true.mp (checkAll p) r.toNat mem
  have cast : (r.toNat : Int) = r := Int.toNat_of_nonneg jr.1
  simp only [checkResidue, cast, decide_eq_true_eq] at checked
  have phaseFields : fields p r (phasePart p r q) = expected r :=
    (fields_between p r _ _ _ (phasePart_decreasing p r last)
      (phasePart_decreasing p r first) (checked.2.trans checked.1.symm)).trans checked.2
  obtain ⟨revPos, revMax⟩ := reverse_bounds p h
  rw [civil_eq p day (Int.le_of_lt revPos) revMax]
  change (⟨p.yearShift + y + _, _, _⟩ : CivilDate) =
    ⟨p.yearShift - 4 * q - 4 + forwardYear r + civilBump r, _, _⟩
  change (⟨p.yearShift + y + (if bump p (yearPart p (yearProduct j)) then 1 else 0),
    (packed p y (yearPart p (yearProduct j)) / p.monthSize).toNat,
    (packed p y (yearPart p (yearProduct j)) % p.monthSize * p.dayMul / 4294967296 + 1).toNat⟩
      : CivilDate) = _
  have lowBits : y % 4 = (forwardYear r - 4) % 4 := by rw [high]; omega
  have packedEq (v : Int) : packed p y v = packed p (forwardYear r - 4) v := by
    simp only [packed, lowBits]
  rw [phase, packedEq]
  simp only [fields, expected, Prod.mk.injEq] at phaseFields
  rw [phaseFields.1, phaseFields.2.1, phaseFields.2.2]
  congr 1
  omega

end Silmaril.Proofs.Numeric.Gregorian.BenjoffeFast32V2
