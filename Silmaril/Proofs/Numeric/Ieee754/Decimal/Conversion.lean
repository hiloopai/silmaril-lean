module

public import Silmaril.Numeric.Ieee754.Decimal.Defs
import Silmaril.Numeric.Ieee754.DecimalLattice
import Mathlib.Tactic.Ring

/-! # Neighbors on the decimal grid and single rounding of exact inputs -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Decimal

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Decimal

variable (F : DecimalFormat)

private theorem limits : F.limit = F.leading * 10 ∧ 0 < F.leading := by
  cases F <;> decide +kernel

private theorem scaled_pow (k : Nat) (q : Int) :
    ((10 ^ k : Nat) : ℚ) * power q = power ((k : Int) + q) := by
  rw [power_add]
  simp [power, zpow_natCast]

private theorem leading_eq (q : Int) :
    (F.leading : ℚ) * power q = power ((F.prec : Int) - 1 + q) := by
  have hp : 1 ≤ F.prec := by cases F <;> decide
  rw [DecimalFormat.leading, scaled_pow, Nat.cast_sub hp, Nat.cast_one]

private theorem scale (n : Number) (q : Int) (h : q ≤ n.exponent) :
    ((n.coefficient * 10 ^ (n.exponent - q).toNat : Nat) : ℚ) * power q = n.value := by
  rw [Nat.cast_mul, mul_assoc, scaled_pow, Int.toNat_of_nonneg (sub_nonneg.mpr h),
    sub_add_cancel]
  rfl

-- At the least quantum the coefficient may be short. Everywhere else it
-- occupies the full precision, so finer grids end strictly below this point.
private def Dense (F : DecimalFormat) (d : Number) : Prop :=
  d.exponent = F.qmin ∨ F.leading ≤ d.coefficient

private theorem quantum_bounds (x : ℚ) (hx : 0 ≤ x) :
    let q := qexp F x
    F.qmin ≤ q ∧ x < (F.limit : ℚ) * power q ∧
      (q = F.qmin ∨ (F.leading : ℚ) * power q ≤ x) := by
  dsimp only
  by_cases hz : x = 0
  · subst x
    simp only [qexp, ↓reduceIte, DecimalFormat.limit, scaled_pow]
    exact ⟨le_rfl, power_positive _, Or.inl True.intro⟩
  have hp := lt_of_le_of_ne hx (Ne.symm hz)
  have hl : power (Int.log 10 x) ≤ x := Int.zpow_log_le_self (b := 10) (by decide) hp
  have hu : x < power (Int.log 10 x + 1) := Int.lt_zpow_succ_log_self (b := 10) (by decide) x
  rw [qexp, ite_eq_right hz, DecimalFormat.limit, scaled_pow, leading_eq]
  refine ⟨le_max_left _ _, hu.trans_le (power_mono (by omega)), ?_⟩
  by_cases h : Int.log 10 x - (F.prec : Int) + 1 ≤ F.qmin
  · exact Or.inl (max_eq_left h)
  · right
    exact (power_mono (by omega)).trans hl

private theorem down_bounds (x : ℚ) (hx : 0 ≤ x) :
    let d := down F x
    F.Admits d ∧ Dense F d ∧ d.value ≤ x ∧ x < (d.coefficient + 1 : ℚ) * power d.exponent := by
  let d := down F x
  obtain ⟨hmin, hmax, hlow⟩ := quantum_bounds F x hx
  have pos := power_positive (qexp F x)
  obtain ⟨hl, hu⟩ := quotient_brackets (x / power (qexp F x)) (div_nonneg hx pos.le)
  have below : d.value ≤ x := (le_div_iff₀ pos).mp hl
  have above : x < (d.coefficient + 1 : ℚ) * power d.exponent := (div_lt_iff₀ pos).mp hu
  have small : (d.coefficient : ℚ) < F.limit :=
    (mul_lt_mul_iff_left₀ pos).mp (below.trans_lt hmax)
  refine ⟨⟨by exact_mod_cast small, hmin⟩, ?_, below, above⟩
  rcases hlow with h | h
  · exact Or.inl h
  · have lt : (F.leading : ℚ) < d.coefficient + 1 :=
      (mul_lt_mul_iff_left₀ pos).mp (h.trans_lt above)
    have hn : F.leading < d.coefficient + 1 := by exact_mod_cast lt
    exact Or.inr (Nat.le_of_lt_succ hn)

private theorem step_bounds (d : Number) (hd : F.Admits d) (full : Dense F d) :
    F.Admits (step F d) ∧ Dense F (step F d) ∧
      (step F d).value = (d.coefficient + 1 : ℚ) * power d.exponent := by
  obtain ⟨bound, lo⟩ := hd
  obtain ⟨ten, pos⟩ := limits F
  unfold step
  split
  · rename_i h
    refine ⟨⟨by dsimp; omega, by dsimp; omega⟩, Or.inr le_rfl, ?_⟩
    have hc : (d.coefficient : ℚ) + 1 = F.leading * 10 := by exact_mod_cast h.trans ten
    simp only [Number.value, power_add, hc, show power 1 = 10 by decide +kernel]
    ring
  · refine ⟨⟨by dsimp; omega, lo⟩, ?_, by simp [Number.value]⟩
    unfold Dense at *
    dsimp
    omega

private theorem finer_lt (d n : Number) (full : Dense F d) (hn : F.Admits n)
    (he : n.exponent < d.exponent) : n.value < d.value := by
  obtain ⟨small, lo⟩ := hn
  have large : F.leading ≤ d.coefficient := by unfold Dense at full; omega
  calc
    n.value < (F.limit : ℚ) * power n.exponent :=
      mul_lt_mul_of_pos_right (by exact_mod_cast small) (power_positive _)
    _ ≤ (F.leading : ℚ) * power d.exponent := by
      rw [DecimalFormat.limit, scaled_pow, leading_eq]
      exact power_mono (by omega)
    _ ≤ d.value := mul_le_mul_of_nonneg_right (by exact_mod_cast large) (power_positive _).le

-- Coarser grids are integral multiples of the spacing of d.
private theorem separated (d n : Number) (full : Dense F d) (hn : F.Admits n) :
    n.value ≤ d.value ∨ (d.coefficient + 1 : ℚ) * power d.exponent ≤ n.value := by
  by_cases h : n.exponent < d.exponent
  · exact Or.inl (finer_lt F d n full hn h).le
  rw [← scale n d.exponent (le_of_not_gt h)]
  let k := n.coefficient * 10 ^ (n.exponent - d.exponent).toNat
  rcases le_or_gt k d.coefficient with hl | hu
  · left
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (power_positive _).le
  · right
    have h' : d.coefficient + 1 ≤ k := hu
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h') (power_positive _).le

private theorem exact_bracket (n : Number) (h : F.Admits n) : Bracket F n.value n n :=
  ⟨h, h, le_rfl, le_rfl, fun _ _ h => h, fun _ _ h => h, fun h => (h rfl).elim⟩

private theorem neighbors (x : ℚ) (hx : 0 ≤ x) :
    let d := down F x
    let u := if d.value = x then d else step F d
    Bracket F x d u ∧ Dense F d ∧ Dense F u := by
  let d := down F x
  obtain ⟨hd, full, below, above⟩ := down_bounds F x hx
  change Bracket F x d (if d.value = x then d else step F d) ∧
    Dense F d ∧ Dense F (if d.value = x then d else step F d)
  split
  · rename_i h
    exact ⟨h ▸ exact_bracket F d hd, full, full⟩
  · rename_i h
    obtain ⟨hu, full', val⟩ := step_bounds F d hd full
    refine ⟨⟨hd, hu, below, val.symm ▸ above.le, ?_, ?_, fun _ => rfl⟩, full, full'⟩
    · intro n hn hle
      exact (separated F d n full hn).resolve_right (not_le.mpr (hle.trans_lt above))
    · intro n hn hle
      rw [val]
      exact (separated F d n full hn).resolve_left
        (not_le.mpr ((lt_of_le_of_ne below h).trans_le hle))

-- Any bracket has the same endpoints as the computed one, even across a carry.
theorem bracket_gap {x : ℚ} {d u : Number} (hx : 0 ≤ x) (h : Bracket F x d u)
    (hne : d.value ≠ u.value) : u.value - d.value = power (qexp F x) := by
  let a := down F x
  let b := if a.value = x then a else step F a
  obtain ⟨⟨ha, hb, al, bu, low, high, _⟩, full, _⟩ := neighbors F x hx
  obtain ⟨hd, hu, dl, uu, lo, hi, _⟩ := h
  have da : d.value = a.value := le_antisymm (low d hd dl) (lo a ha al)
  have ub : u.value = b.value := le_antisymm (hi b hb bu) (high u hu uu)
  have ax : a.value ≠ x := fun eq => hne (by simp [da, ub, b, eq])
  rw [da, ub, show b = step F a from ite_eq_right ax, (step_bounds F a ha full).2.2]
  change _ - a.coefficient * power a.exponent = power a.exponent
  ring

private theorem fits_le (n : Number) (h : F.Fits n) : n.value ≤ F.maxFinite.value := by
  obtain ⟨⟨hc, _⟩, he⟩ := h
  have bound : n.coefficient ≤ F.limit - 1 := by omega
  exact mul_le_mul (by exact_mod_cast bound) (power_mono he)
    (power_positive _).le (Nat.cast_nonneg _)

theorem roundWith_spec (mode : RoundingMode) (neg : Bool) (x : ℚ) (hx : 0 ≤ x) :
    RoundSpec F mode neg x (roundWith F mode neg x) := by
  let d := down F x
  let u := if d.value = x then d else step F d
  let r := choose mode neg x d u
  obtain ⟨hb, hd, hu⟩ := neighbors F x hx
  have cases' : r = d ∨ r = u := Std.pickBy_cases _ _ _ _ _ _ _
  have valid : F.Admits r ∧ Dense F r := by
    rcases cases' with h | h
    · rw [h]; exact ⟨hb.1, hd⟩
    · rw [h]; exact ⟨hb.2.1, hu⟩
  have hr : r.value = Std.pick mode neg (d.coefficient % 2 = 0) x d.value u.value :=
    Std.pickBy_map Number.value _ _ _ _ _ _ _
  refine ⟨d, u, hb, ?_⟩
  rw [← hr]
  have out : roundWith F mode neg x =
      if h : F.Fits r then ⟨.finite neg r h, finiteFlags F x r.value⟩
      else overflow F mode neg := rfl
  rw [out]
  by_cases h : F.Fits r
  · simp [h, not_lt.mpr (fits_le F r h), datum]
  · have hi : F.qmax < r.exponent := lt_of_not_ge fun e => h ⟨valid.1, e⟩
    have big := finer_lt F r F.maxFinite valid.2 F.maxFinite_fits.1 hi
    simp [h, big]

private theorem clamp_value (n : Number) : (clamp F n).value = n.value := by
  unfold clamp
  split
  · rename_i h
    simp [Number.value, h]
  · split
    · rename_i h
      exact scale n _ h.le
    · rfl

theorem ofNumberWith_fits (mode : RoundingMode) (neg : Bool) (n : Number) (h : F.Fits n) :
    ofNumberWith mode neg n = .pure (.finite neg n h) := by
  have same : clamp F n = n := by
    obtain ⟨c, e⟩ := n
    have ⟨⟨_, lo⟩, hi⟩ := h
    simp only [clamp, min_eq_right hi, max_eq_right lo, not_lt.mpr hi, ↓reduceIte]
    split <;> simp_all
  simp [ofNumberWith, same, h]

theorem ofNumberWith_spec (mode : RoundingMode) (neg : Bool) (n : Number) :
    RoundSpec F mode neg n.value (ofNumberWith mode neg n) := by
  unfold ofNumberWith
  dsimp only
  split
  · rename_i h
    rw [← clamp_value F n]
    refine ⟨_, _, exact_bracket F _ h.1, ?_⟩
    rw [Std.pick_self]
    simp [not_lt.mpr (fits_le F _ h), datum, Result.pure, Flags.empty, finiteFlags]
  · exact roundWith_spec F mode neg _ (mul_nonneg (Nat.cast_nonneg _) (power_positive _).le)

theorem ofRatWith_spec (mode : RoundingMode) (x : ℚ) :
    RoundSpec F mode (decide (x < 0)) |x| (ofRatWith mode x) := by
  unfold ofRatWith
  split
  · subst x
    simpa [Number.value] using ofNumberWith_spec F mode false ⟨0, 0⟩
  · exact roundWith_spec F mode _ _ (abs_nonneg _)

theorem exact_of_fits {mode : RoundingMode} {neg : Bool} {x : ℚ} {out : Result (Decimal F)}
    (spec : RoundSpec F mode neg x out) (n : Number) (hn : F.Fits n) (he : n.value = x) :
    out.value.datum = .fin neg x ∧ out.flags = Flags.empty := by
  obtain ⟨d, u, ⟨_, _, hl, hu, lower, upper, _⟩, h⟩ := spec
  have hd := le_antisymm hl (he ▸ lower n hn.1 he.le)
  have up := le_antisymm (he ▸ upper n hn.1 he.ge) hu
  have small : x ≤ F.maxFinite.value := he ▸ fits_le F n hn
  simpa [hd, up, Std.pick_self, not_lt.mpr small, finiteFlags, Flags.empty] using h

theorem ofRat?_spec (x : ℚ) :
    match ofRat? (F := F) x with
    | some y => y.datum = .fin (decide (x < 0)) |x|
    | none => ∀ n, F.Fits n → n.value ≠ |x| := by
  have spec := ofRatWith_spec F .nearestTiesToEven x
  unfold ofRat?
  dsimp only
  split_ifs with h
  · intro n hn he
    rw [(exact_of_fits F spec n hn he).2] at h
    cases h
  · obtain ⟨d, u, _, hr⟩ := spec
    dsimp only at hr
    split at hr
    · rw [hr] at h
      exact (h rfl).elim
    · rw [hr.2] at h
      simp only [finiteFlags, decide_eq_true_eq, not_not] at h
      simpa only [h] using hr.1

-- Uniqueness is numerical, since a different cohort can have the same magnitude.
theorem unique {mode : RoundingMode} {neg : Bool} {x : ℚ} {a b : Result (Decimal F)}
    (ha : RoundSpec F mode neg x a) (hb : RoundSpec F mode neg x b) :
    a.value.datum = b.value.datum ∧ a.flags = b.flags := by
  obtain ⟨d, u, ⟨vd, vu, dl, ul, down, up, parity⟩, ra⟩ := ha
  obtain ⟨d', u', ⟨vd', vu', dl', ul', down', up', parity'⟩, rb⟩ := hb
  have hd := le_antisymm (down' d vd dl) (down d' vd' dl')
  have hu := le_antisymm (up u' vu' ul') (up' u vu ul)
  have picked : Std.pick mode neg (d.coefficient % 2 = 0) x d.value u.value =
      Std.pick mode neg (d'.coefficient % 2 = 0) x d'.value u'.value := by
    by_cases h : d.value = u.value
    · rw [← hd, ← hu, h, Std.pick_self, Std.pick_self]
    · have he : d.exponent = d'.exponent :=
        (parity h).trans (parity' (by rwa [← hd, ← hu])).symm
      have hc : d.coefficient = d'.coefficient := by
        have eq := hd
        rw [Number.value, Number.value, he] at eq
        exact_mod_cast mul_right_cancel₀ (power_positive _).ne' eq
      rw [hc, hd, hu]
  rw [picked] at ra
  dsimp only at ra rb
  split at ra <;> simp_all

-- Any equivalent representation at a coarser quantum supplies a factor of ten.
theorem divisible_of_coarser (n m : Number) (eq : m.value = n.value)
    (lt : n.exponent < m.exponent) : n.coefficient % 10 = 0 := by
  rw [← scale m n.exponent lt.le, Number.value] at eq
  have hc : m.coefficient * 10 ^ (m.exponent - n.exponent).toNat = n.coefficient := by
    exact_mod_cast mul_right_cancel₀ (power_positive _).ne' eq
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (m.exponent - n.exponent).toNat ≠ 0 by omega)
  rw [← hc, hk, pow_succ, ← mul_assoc, Nat.mul_mod_left]

theorem roundWith_finest (mode : RoundingMode) (neg : Bool) (x : ℚ) (hx : 0 ≤ x)
    (b : Bool) (n : Number) (hn : F.Fits n)
    (eq : (roundWith F mode neg x).value = .finite b n hn)
    (m : Number) (hm : F.Fits m) (he : m.value = n.value) : n.exponent ≤ m.exponent := by
  have full : Dense F n := by
    let d := down F x
    let u := if d.value = x then d else step F d
    let r := choose mode neg x d u
    have hr : r = d ∨ r = u := Std.pickBy_cases _ _ _ _ _ _ _
    obtain ⟨_, hd, hu⟩ := neighbors F x hx
    change (if h : F.Fits r then ⟨.finite neg r h, finiteFlags F x r.value⟩
      else overflow F mode neg).value = .finite b n hn at eq
    split at eq
    · have rn : r = n := (Decimal.finite.inj eq).2
      rw [← rn]
      rcases hr with h | h <;> rw [h] <;> assumption
    · have max : Dense F F.maxFinite := Or.inr (by cases F <;> decide +kernel)
      unfold overflow at eq
      dsimp only at eq
      split_ifs at eq <;> cases eq <;> exact max
  exact le_of_not_gt fun lt => (finer_lt F n m full hm.1 lt).ne he

end Silmaril.Proofs.Numeric.Ieee754.Decimal
