module

public import Silmaril.Numeric.Approx.Spacing.Defs
public import Silmaril.Numeric.Ieee754.Precision.Defs
import Silmaril.Proofs.Numeric.Approx.Spacing.Carriers
import Silmaril.Proofs.Numeric.Approx.Spacing.Radix
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Silmaril.Numeric.Ieee754.Decimal.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Numeric.Approx.Spacing

open Silmaril.Numeric.Approx.Formats Silmaril.Numeric.Approx.Spacing Silmaril.Numeric.Ieee754

variable (g : Radix)

theorem normal_eq : (g.leading : ℚ) * g.minSubnormal = g.minNormal := by
  rw [Radix.leading, Radix.minSubnormal, scale, Radix.lo, Floating.qmin, digits_eq,
    Radix.minNormal, Floating.minNormal]
  congr 1
  omega

theorem normal : g.Contains g.minNormal ∧ g.minSubnormal < g.minNormal := by
  rw [← normal_eq]
  have hs := sizes g
  refine ⟨fits g (by omega) le_rfl (range_exp g), ?_⟩
  simpa only [one_mul] using mul_lt_mul_of_pos_right
    (show (1 : ℚ) < g.leading by exact_mod_cast hs.1) (show 0 < g.minSubnormal from pos g _)

theorem tiny_step {x : ℚ} (hx : 0 ≤ x) (ht : x ≤ g.minNormal) :
    g.exponent x = g.lo := by
  by_cases hz : x = 0
  · simp [Radix.exponent, hz]
  have hl := Int.zpow_log_le_self (show 1 < g.base from g.radix_ge) (lt_of_le_of_ne hx (Ne.symm hz))
  have k : Int.log g.base x ≤ g.emin := by
    by_contra a
    exact (not_lt_of_ge (hl.trans ht))
      (zpow_lt_zpow_right₀ (base_gt g) (lt_of_not_ge a))
  rw [Radix.exponent, ite_eq_right hz, max_eq_left]
  unfold Radix.lo Floating.qmin
  have := digits_eq g
  omega

theorem at_power {k : ℤ} (hl : g.emin ≤ k) (hu : k ≤ g.emax) :
    let x := g.power k
    let t := g.power (k - g.digits)
    g.Contains x ∧ g.sample x =
      ⟨x, t, some (x - if k = g.emin then t else t / g.base), some (x + t)⟩ := by
  let q := k - (g.digits : ℤ)
  have a : g.lo ≤ q := by unfold q Radix.lo Floating.qmin; have := digits_eq g; omega
  have b : q ≤ g.hi := by unfold q Radix.hi Floating.qmax; have := digits_eq g; omega
  have he : (g.leading : ℚ) * g.power q = g.power k := by
    rw [Radix.leading, scale, show (g.digits : ℤ) + q = k by unfold q; omega]
  have hp := pos g k
  have exp : g.exponent (g.power k) = q := by
    rw [Radix.exponent, ite_eq_right hp.ne',
      show Int.log g.base (g.power k) = k from Int.log_zpow g.radix_ge k, max_eq_right a]
  have hs := sizes g
  have hm : g.power k < g.maxFinite := by
    have h := fits g hs.2 a b
    have hle := (le_abs_self _).trans h.2
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, he] at hle
    linarith [pos g q]
  refine ⟨he ▸ fits g (n := g.leading) (by omega) a b, ?_⟩
  have equiv : g.lo < q ↔ k ≠ g.emin := by
    unfold Radix.lo Floating.qmin q
    have := digits_eq g
    omega
  have divided : g.power (q - 1) = g.power q / g.base := by
    unfold Radix.power Floating.quantum
    rw [zpow_sub₀ (ne_of_gt (zero_lt_one.trans (base_gt g))), zpow_one]
  simp only [Radix.sample, ite_eq_right hp.not_gt, Radix.magnitude, exp,
    he, and_true, equiv, ite_eq_left hm, divided, ite_not]
  rfl

theorem one : g.Contains 1 ∧ (g.sample 1).upper = some (1 + g.epsilon) := by
  obtain ⟨h, hs⟩ := at_power g g.emin_le g.emax_ge
  have eq : g.power 0 = 1 := zpow_zero _
  rw [eq] at h hs
  exact ⟨h, by rw [hs, zero_sub]; rfl⟩

theorem relative_step {x : ℚ} (hx : g.minNormal ≤ x) :
    g.power (g.exponent x) / 2 ≤ x * g.unitRoundoff := by
  have he : (g.leading : ℚ) * g.power (g.exponent x) ≤ x := by
    rcases (bounds g ((pos g g.emin).le.trans hx)).2.1 with a | a
    · rw [a]
      exact (normal_eq g).le.trans hx
    · exact a
  have eq : (g.leading : ℚ) * g.epsilon = 1 := by
    rw [Radix.leading, Radix.epsilon, scale, add_neg_cancel, Radix.power, Floating.quantum, zpow_zero]
  unfold Radix.unitRoundoff
  have h := mul_le_mul_of_nonneg_right he (show 0 ≤ g.epsilon from (pos g _).le)
  rw [mul_right_comm, eq, one_mul] at h
  linarith

theorem binary_exponent (f : Std.BinFormat) {x : ℚ} (h : 0 < x) :
    (Radix.binary f).exponent x = f.grid.qexpQ x := by
  rw [Std.Grid.qexpQ_eq _ h, Radix.exponent, ite_eq_right h.ne', digits_eq, max_comm]
  rfl

theorem decimal_exponent (F : DecimalFormat) (x : ℚ) :
    (Radix.decimal F).exponent x = Decimal.qexp F x := by
  rw [Radix.exponent, (decimal_params F).2.1, digits_eq, Decimal.qexp]
  simp only [Radix.decimal, Radix.base, Floating.decimal, sub_sub_eq_add_sub]
  congr 2
  omega

theorem binary_bound (f : Std.BinFormat) (x : ℚ) :
    Precision.errorBound f x = (Radix.binary f).errorBound x := by
  have half (k : ℤ) : (2 : ℚ) ^ k / 2 = 2 ^ (k - 1) := by
    rw [zpow_sub₀ (by norm_num), zpow_one]
  simp only [Precision.errorBound, Radix.errorBound, Radix.minNormal, Radix.minSubnormal,
    Radix.unitRoundoff, Radix.epsilon, Radix.lo, Radix.power, Radix.binary, Radix.digits,
    Floating.minNormal, Floating.quantum, Floating.qmin, Floating.binary, Nat.cast_ofNat,
    Nat.cast_sub f.one_le_prec, Nat.cast_one, half]
  rw [show f.emin - ((f.prec : ℤ) - 1) - 1 = f.emin - f.prec by omega,
      show -((f.prec : ℤ) - 1) - 1 = -(f.prec : ℤ) by omega]

/-- Any tight bracket at the exact input fits within one local quantum. -/
theorem bracket_width {x d u : ℚ} (hx : 0 ≤ x)
    (lower : ∀ y, g.Rep y → y ≤ x → y ≤ d)
    (upper : ∀ y, g.Rep y → x ≤ y → u ≤ y) :
    u - d ≤ g.power (g.exponent x) := by
  let q := g.exponent x
  let t := g.power q
  let n := ⌊x / t⌋₊
  have ht : 0 < t := pos g q
  obtain ⟨hl, h, hu⟩ := bounds g hx
  have hd : (n : ℚ) * t ≤ x := (le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg hx ht.le))
  have hu' : x ≤ (n + 1 : ℕ) * t := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (x / t))).le
  have hn : n < g.limit := Nat.cast_lt.mp (lt_of_mul_lt_mul_right (hd.trans_lt hu) ht.le)
  have hj : q = g.lo ∨ g.leading ≤ n :=
    h.imp_right fun a => Nat.le_floor ((le_div_iff₀ ht).mpr a)
  have ha := stride g hn hl hj
  have h₁ := lower _ ha.1 hd
  have h₂ := upper _ ha.2.1 hu'
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h₂
  linarith

theorem decimal_error (F : DecimalFormat) (x : ℚ) (hm : |x| ≤ F.maxFinite.value) :
    ∃ y, read? (Decimal.ofRatWith (F := F) .nearestTiesToEven x).value.datum = some y ∧
      |y - x| ≤ (Radix.decimal F).errorBound |x| := by
  let g := Radix.decimal F
  let s := decide (x < 0)
  obtain ⟨d, u, ⟨_, _, hd, hu, low, high, _⟩, spec⟩ :=
    Decimal.ofRatWith_spec (F := F) .nearestTiesToEven x
  let r := Std.pick .nearestTiesToEven s (d.coefficient % 2 = 0) |x| d.value u.value
  have width : u.value - d.value ≤ g.power (g.exponent |x|) := by
    apply bracket_width g (abs_nonneg x)
    · intro y hy hle
      obtain ⟨n, hn, rfl⟩ := (decimal_rep F y).mp hy
      exact low n hn hle
    · intro y hy hle
      obtain ⟨n, hn, rfl⟩ := (decimal_rep F y).mp hy
      exact high n hn hle
  have top := high F.maxFinite F.maxFinite_fits.1 hm
  have near : r ≤ F.maxFinite.value ∧ |r - abs x| ≤ g.power (g.exponent |x|) / 2 := by
    simp only [r, Std.pick, Std.pickBy]
    split_ifs <;> constructor
    all_goals first | linarith | (rw [abs_le]; constructor <;> linarith)
  change (if F.maxFinite.value < r then _ else _) at spec
  rw [ite_eq_right near.1.not_gt] at spec
  refine ⟨Std.signed s r, by rw [spec.1]; rfl, ?_⟩
  have he : |Std.signed s r - x| = |r - abs x| := by
    have h : |Std.signed s r - Std.signed s (abs x)| = |r - abs x| := Precision.signed_error s |x| r
    rwa [show Std.signed s (abs x) = x from signed_abs x] at h
  rw [he]
  change _ ≤ g.errorBound |x|
  unfold Radix.errorBound
  split
  · rename_i h
    simpa only [tiny_step g (abs_nonneg x) h.le, Radix.minSubnormal] using near.2
  · rename_i h
    exact near.2.trans (relative_step g (le_of_not_gt h))

end Silmaril.Proofs.Numeric.Approx.Spacing
