module

public import Silmaril.Numeric.Ieee754.Decimal.Defs
public import Mathlib.Analysis.Real.Sqrt
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Conversion
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Arithmetic
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Integral
import Silmaril.Numeric.Ieee754.DecimalLattice
import Mathlib.Tactic.Linarith

/-! # Square root on the decimal grid -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Decimal

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Decimal

variable {F : DecimalFormat}

-- There is room for a full coefficient and even a carry at the root's decade.
private theorem sqrt_range (n : Number) (hn : F.Fits n) (hp : 0 < n.value) :
    let q := sqrtQexp F n.value
    F.qmin ≤ q ∧ q + 1 ≤ F.qmax ∧
    ((F.leading : ℚ) * power q) ^ 2 ≤ n.value ∧ n.value < ((F.limit : ℚ) * power q) ^ 2 := by
  let l := Int.log 10 n.value
  have low : power l ≤ n.value := Int.zpow_log_le_self (b := 10) (by decide) hp
  have high : n.value < power (l + 1) := Int.lt_zpow_succ_log_self (b := 10) (by decide) _
  obtain ⟨⟨small, lo⟩, hi⟩ := hn
  have one : 1 ≤ n.coefficient := by
    by_contra! bad
    simp [Number.value, show n.coefficient = 0 by omega] at hp
  have bot : power F.qmin ≤ n.value := (power_mono lo).trans
    (le_mul_of_one_le_left (power_positive _).le (by exact_mod_cast one))
  have top : n.value < power (F.emax + 1) := calc
    _ < (F.limit : ℚ) * power n.exponent :=
      mul_lt_mul_of_pos_right (by exact_mod_cast small) (power_positive _)
    _ ≤ _ := by
      rw [DecimalFormat.limit, scaled_pow]
      exact power_mono (by unfold DecimalFormat.qmax at hi; omega)
  have lb : F.qmin ≤ l := by
    by_contra! bad
    exact (bot.trans_lt high).not_ge (power_mono (by omega))
  have ub : l ≤ F.emax := by
    by_contra! bad
    exact (low.trans_lt top).not_ge (power_mono (by omega))
  have safe : F.emin ≤ F.qmin / 2 ∧ F.emax / 2 + 1 ≤ F.emax := by cases F <;> decide +kernel
  dsimp only [sqrtQexp]
  refine ⟨by unfold DecimalFormat.qmin; omega, by unfold DecimalFormat.qmax; omega, ?_, ?_⟩
  · rw [leading_eq, pow_two, ← power_add]
    exact (power_mono (by omega)).trans low
  · rw [DecimalFormat.limit, scaled_pow, pow_two, ← power_add]
    exact high.trans_le (power_mono (by omega))

private theorem root_floor (x t : ℚ) (hx : 0 ≤ x) (ht : 0 < t) :
    let k := Nat.sqrt ⌊x / t^2⌋₊
    ((k : ℚ) * t)^2 ≤ x ∧ x < (((k : ℚ) + 1) * t)^2 := by
  let v := x / t^2
  let k := Nat.sqrt ⌊v⌋₊
  have vp : 0 ≤ v := div_nonneg hx (sq_nonneg _)
  have hl : k^2 ≤ ⌊v⌋₊ := Nat.sqrt_le' _
  have hu : ⌊v⌋₊ < (k + 1)^2 := Nat.lt_succ_sqrt' _
  have low : (k : ℚ)^2 ≤ v := le_trans (by exact_mod_cast hl) (Nat.floor_le vp)
  have high : v < ((k : ℚ) + 1)^2 := by
    have h := (Nat.floor_lt vp).mp hu
    exact_mod_cast h
  dsimp only
  rw [mul_pow, mul_pow]
  exact ⟨(le_div_iff₀ (sq_pos_of_pos ht)).mp low, (div_lt_iff₀ (sq_pos_of_pos ht)).mp high⟩

private theorem square_le {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2 ≤ b^2 ↔ a ≤ b := pow_le_pow_iff_left₀ ha hb (by decide)

private theorem sqrt_neighbors (n : Number) (hn : F.Fits n) (hp : 0 < n.value) :
    let d := sqrtDown F n.value
    let u := if d.value ^ 2 = n.value then d else step F d
    SqrtBracket F n.value d u ∧ Dense F d ∧ Dense F u := by
  let d := sqrtDown F n.value
  let c := d.coefficient
  let q := d.exponent
  have qp := power_positive q
  obtain ⟨lo, hi, bot, top⟩ := sqrt_range n hn hp
  change F.qmin ≤ q at lo
  change q + 1 ≤ F.qmax at hi
  change ((F.leading : ℚ) * power q)^2 ≤ n.value at bot
  change n.value < ((F.limit : ℚ) * power q)^2 at top
  obtain ⟨hl, hu⟩ := root_floor n.value (power q) hp.le qp
  change d.value ^ 2 ≤ n.value at hl
  change n.value < (((c : ℚ) + 1) * power q)^2 at hu
  have small : c < F.limit := by
    by_contra! bad
    have h : (F.limit : ℚ) * power q ≤ d.value :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast bad) qp.le
    exact (hl.trans_lt top).not_ge ((square_le (by positivity) (positive_grid d)).mpr h)
  have large : F.leading ≤ c := by
    by_contra! bad
    have h : ((c : ℚ) + 1) * power q ≤ (F.leading : ℚ) * power q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt bad) qp.le
    exact (bot.trans_lt hu).not_ge ((square_le (by positivity) (by positivity)).mpr h)
  have hd : F.Fits d := ⟨⟨small, lo⟩, by omega⟩
  have full : Dense F d := .inr large
  have normal : power F.emin ≤ d.value := calc
    _ ≤ (F.leading : ℚ) * power q := by
      rw [leading_eq]
      exact power_mono (by unfold DecimalFormat.qmin at lo; omega)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast large) qp.le
  change SqrtBracket F n.value d (if d.value ^ 2 = n.value then d else step F d) ∧
    Dense F d ∧ Dense F (if d.value ^ 2 = n.value then d else step F d)
  split
  · rename_i h
    refine ⟨⟨hd, hd, normal, hl, h.ge, ?_, ?_, rfl⟩, full, full⟩
    · exact fun m _ hm => (square_le (positive_grid m) (positive_grid d)).mp (hm.trans h.ge)
    · exact fun m _ hm => (square_le (positive_grid d) (positive_grid m)).mp (hl.trans hm)
  · rename_i h
    obtain ⟨ok, full', eq⟩ := step_bounds F d hd.1 full
    have valid : F.Fits (step F d) := ⟨ok, by unfold step; split <;> dsimp <;> omega⟩
    rw [← eq] at hu
    refine ⟨⟨hd, valid, normal, hl, hu.le, ?_, ?_, rfl⟩, full, full'⟩
    · intro m hm hm'
      rcases separated F d m full hm with hle | hge
      · exact hle
      rw [← eq] at hge
      exact ((hm'.trans_lt hu).not_ge
        ((square_le (positive_grid _) (positive_grid _)).mpr hge)).elim
    · intro m hm hm'
      rcases separated F d m full hm with hle | hge
      · exact (((lt_of_le_of_ne hl h).trans_le hm').not_ge
          ((square_le (positive_grid _) (positive_grid _)).mpr hle)).elim
      exact eq ▸ hge

theorem sqrt_spec (mode : RoundingMode) (x : Decimal F) (p : Policy) :
    SqrtSpec mode p.nan x (sqrtWith mode x p) := by
  cases x with
  | nan a s diag => exact deliver_spec mode p.nan [.nan a s diag] 0 (.nan s)
  | inf a =>
    cases a
    · rfl
    · exact deliver_spec mode p.nan [Decimal.inf (F := F) true] 0 (.nan true)
  | finite b n hn =>
    let q := n.exponent / 2
    by_cases hz : n.value = 0
    · let z : Number := ⟨0, q⟩
      have fit : F.Fits z := by
        have zero : F.qmin ≤ 0 ∧ 0 ≤ F.qmax := by cases F <;> decide +kernel
        obtain ⟨⟨c, lo⟩, hi⟩ := hn
        unfold DecimalFormat.Fits DecimalFormat.Admits
        dsimp [z, q]
        omega
      have eq := deliver_fits mode p.nan [.finite b n hn] b z fit
      simp only [show z.value = 0 by simp [z, Number.value]] at eq
      simp only [SqrtSpec, sqrtWith, datum, hz, ↓reduceIte]
      exact eq
    cases b
    · have hp := lt_of_le_of_ne (positive_grid n) (Ne.symm hz)
      let d := sqrtDown F n.value
      let u := if d.value ^ 2 = n.value then d else step F d
      let r := sqrtChoose mode n.value d u
      obtain ⟨hb, hd, hu⟩ := sqrt_neighbors n hn hp
      have ends : r = d ∨ r = u := Std.pickBy_cases _ _ _ _ _ _ _
      have ok : F.Fits r ∧ Dense F r := by
        rcases ends with h | h <;> rw [h]
        · exact ⟨hb.1, hd⟩
        · exact ⟨hb.2.1, hu⟩
      let out : Result (Decimal F) :=
        ⟨.finite false r ok.1, { inexact := decide (r.value ^ 2 ≠ n.value) }⟩
      have eq : sqrtPositive F mode n = withPreferred q out := by
        unfold sqrtPositive
        exact dite_eq_left ok.1
      simp only [SqrtSpec, sqrtWith, datum, hz, Bool.false_eq_true, ↓reduceIte, eq]
      refine ⟨d, u, hb, preferred_spec q out ?_⟩
      intro b t ht he m hm hv
      have rt : r = t := (Decimal.finite.inj he).2
      subst t
      exact le_of_not_gt fun h => (finer_lt F r m ok.2 hm.1 h).ne hv
    · simp only [SqrtSpec, sqrtWith, datum, hz, ↓reduceIte]
      exact deliver_spec mode p.nan [.finite true n hn] q (.nan true)

-- Transport the rational square comparisons to distances from the true real root.
theorem sqrt_real {x : ℚ} {d u : Number} (h : SqrtBracket F x d u) (mode : RoundingMode) :
    let y := Real.sqrt (x : ℝ)
    (d.value : ℝ) ≤ y ∧ y ≤ (u.value : ℝ) ∧
    (∀ m, F.Admits m → (m.value : ℝ) ≤ y → m.value ≤ d.value) ∧
    (∀ m, F.Admits m → y ≤ (m.value : ℝ) → u.value ≤ m.value) ∧
    ((sqrtChoose mode x d u).value : ℝ) =
      Std.pick mode false (d.coefficient % 2 = 0) y (d.value : ℝ) (u.value : ℝ) := by
  let y := Real.sqrt (x : ℝ)
  obtain ⟨_, _, _, hl, hu, low, high, _⟩ := h
  have yp : 0 ≤ y := Real.sqrt_nonneg _
  have yy : y^2 = (x : ℝ) := Real.sq_sqrt (by exact_mod_cast (sq_nonneg d.value).trans hl)
  have pos (m : Number) : (0 : ℝ) ≤ m.value := by exact_mod_cast positive_grid m
  have lower (m : Number) : (m.value : ℝ) ≤ y ↔ m.value^2 ≤ x := by
    rw [← pow_le_pow_iff_left₀ (pos m) yp (by decide : 2 ≠ 0), yy, ← Rat.cast_pow, Rat.cast_le]
  have upper (m : Number) : y ≤ (m.value : ℝ) ↔ x ≤ m.value^2 := by
    rw [← pow_le_pow_iff_left₀ yp (pos m) (by decide : 2 ≠ 0), yy, ← Rat.cast_pow, Rat.cast_le]
  refine ⟨(lower d).mpr hl, (upper u).mpr hu, fun m hm le => low m hm ((lower m).mp le),
    fun m hm le => high m hm ((upper m).mp le), ?_⟩
  let a : ℝ := d.value
  let b : ℝ := u.value
  have hp : 0 ≤ a + b := add_nonneg (pos d) (pos u)
  have hy : 0 ≤ 2 * y := by positivity
  have hh : (2 * y)^2 = ((4 * x : ℚ) : ℝ) := by rw [mul_pow, yy]; push_cast; ring
  have hu' : (a + b)^2 = (((d.value + u.value)^2 : ℚ) : ℝ) := by push_cast; rfl
  unfold sqrtChoose Std.pick
  rw [Std.pickBy_map (fun n : Number => (n.value : ℝ))]
  apply Std.pickBy_congr
  · change _ ↔ y - a < b - y
    rw [show y - a < b - y ↔ 2*y < a+b by constructor <;> intro h <;> linarith,
      ← pow_lt_pow_iff_left₀ hy hp (by decide : 2 ≠ 0), hh, hu', Rat.cast_lt]
  · change _ ↔ b - y < y - a
    rw [show b - y < y - a ↔ a+b < 2*y by constructor <;> intro h <;> linarith,
      ← pow_lt_pow_iff_left₀ hp hy (by decide : 2 ≠ 0), hh, hu', Rat.cast_lt]
  · rfl

end Silmaril.Proofs.Numeric.Ieee754.Decimal
