module

public import Silmaril.Numeric.Ieee754.Integers.Defs
public import Silmaril.Numeric.Ieee754.Defs
import Silmaril.Numeric.Ieee754.Thms
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Integers

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std

variable (f : BinFormat)

private theorem admits_zero : f.grid.Admits 0 := by
  have := f.two_le_prec
  have := f.one_le_emax
  simp [Grid.Admits, BinFormat.grid, BinFormat.qmin, BinFormat.emin]
  omega

private theorem rep_small {n : ℕ} (hn : n ≤ 2 ^ f.prec) : f.grid.Rep (n : ℚ) := by
  simpa using f.grid.rep_mul (K := ℚ) f.one_le_prec hn (admits_zero f)

-- For an integer, a negative quantum exponent can always be replaced by zero.
theorem integerExact_iff (z : ℤ) :
    f.IntegerExact z ↔ (z.natAbs : ℚ) ≤ f.maxFinite ∧
      ∃ k s : ℕ, k < 2 ^ f.prec ∧ z.natAbs = k * 2 ^ s := by
  constructor
  · rintro ⟨⟨k, e, hk, _, he⟩, hm⟩
    refine ⟨hm, ?_⟩
    by_cases h : 0 ≤ e
    · refine ⟨k, e.toNat, hk, ?_⟩
      rw [← Int.toNat_of_nonneg h, zpow_natCast] at he
      exact_mod_cast he
    · have hpow : (2 : ℚ) ^ e ≤ 1 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_of_not_ge h)
      have hl : (z.natAbs : ℚ) ≤ k := by
        rw [he]
        exact mul_le_of_le_one_right (by positivity) hpow
      have hl' : z.natAbs ≤ k := by exact_mod_cast hl
      exact ⟨z.natAbs, 0, hl'.trans_lt hk, by simp⟩
  · rintro ⟨hm, k, s, hk, hs⟩
    refine ⟨⟨k, s, hk, (admits_zero f).mono (by omega), ?_⟩, hm⟩
    simp [hs]

theorem integerExact_iff_dvd (z : ℤ) (s : ℕ)
    (hl : 2 ^ (f.prec - 1 + s) ≤ z.natAbs) (hu : z.natAbs < 2 ^ (f.prec + s)) :
    f.IntegerExact z ↔ (z.natAbs : ℚ) ≤ f.maxFinite ∧ 2 ^ s ∣ z.natAbs := by
  rw [integerExact_iff]
  constructor
  · rintro ⟨hm, k, e, hk, hn⟩
    have he : s ≤ e := by
      by_contra! h
      have hp := f.one_le_prec
      have hlt : z.natAbs < 2 ^ (f.prec + e) := by
        rw [hn, pow_add]
        exact mul_lt_mul_of_pos_right hk (by positivity)
      exact hl.not_gt (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    exact ⟨hm, hn.symm ▸ (pow_dvd_pow 2 he).mul_left k⟩
  · rintro ⟨hm, k, hk⟩
    rw [hk, mul_comm, pow_add] at hu
    exact ⟨hm, k, s, lt_of_mul_lt_mul_right hu (by positivity), hk.trans (mul_comm _ _)⟩

private theorem four_le : 4 ≤ 2 ^ f.prec :=
  Nat.pow_le_pow_right (n := 2) (by decide) f.two_le_prec

-- Even the next spaced integer fits when the binade starting at 2^p is present.
private theorem next_le_maxFinite (he : f.prec ≤ f.emax) :
    (2 : ℚ) ^ f.prec + 2 ≤ f.maxFinite := by
  have h : (4 : ℚ) ≤ 2 ^ f.prec := by exact_mod_cast four_le f
  have hp : (2 : ℚ) ≤ 2 ^ ((f.emax : ℤ) - ((f.prec : ℤ) - 1)) := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
      (show (1 : ℤ) ≤ (f.emax : ℤ) - ((f.prec : ℤ) - 1) by omega)
  exact (show (2 : ℚ) ^ f.prec + 2 ≤ (2 ^ f.prec - 1) * 2 by linarith).trans
    (mul_le_mul_of_nonneg_left hp (by linarith))

theorem integerExact_of_le (he : f.prec ≤ f.emax) {z : ℤ} (hz : z.natAbs ≤ 2 ^ f.prec) :
    f.IntegerExact z := by
  have h : (z.natAbs : ℚ) ≤ 2 ^ f.prec := by exact_mod_cast hz
  exact ⟨rep_small f hz, by linarith [next_le_maxFinite f he]⟩

private theorem even_large {z : ℤ} (hz : f.IntegerExact z) (hl : 2 ^ f.prec ≤ z.natAbs) :
    z.natAbs % 2 = 0 := by
  obtain ⟨_, k, s, hk, h⟩ := (integerExact_iff f z).mp hz
  cases s with
  | zero => simp at h; omega
  | succ s => simp [h, pow_succ, ← mul_assoc]

theorem integerSafe_iff (he : f.prec ≤ f.emax) (z : ℤ) :
    f.IntegerSafe z ↔ z.natAbs < 2 ^ f.prec := by
  constructor
  · rintro ⟨hz, hm, hp⟩
    by_contra! h
    have := even_large f hz h
    by_cases hs : 0 ≤ z
    · have := even_large f hp (by omega)
      omega
    · have := even_large f hm (by omega)
      omega
  · intro h
    exact ⟨integerExact_of_le f he (by omega), integerExact_of_le f he (by omega),
      integerExact_of_le f he (by omega)⟩

private theorem pow_eq_four_mul : 2 ^ f.prec = 4 * 2 ^ (f.prec - 2) := by
  have := f.two_le_prec
  conv_lhs => rw [show f.prec = 2 + (f.prec - 2) by omega, pow_add]
  rfl

theorem not_integerExact_succ {z : ℤ} (hz : z.natAbs = 2 ^ f.prec + 1) :
    ¬ f.IntegerExact z := by
  intro h
  have := even_large f h (by omega)
  have := pow_eq_four_mul f
  omega

theorem integerExact_add_two (he : f.prec ≤ f.emax) {z : ℤ} (hz : z.natAbs = 2 ^ f.prec + 2) :
    f.IntegerExact z := by
  apply (integerExact_iff f z).mpr
  have h := pow_eq_four_mul f
  have := four_le f
  refine ⟨?_, 2 * 2 ^ (f.prec - 2) + 1, 1, by omega, by omega⟩
  simpa [hz] using next_le_maxFinite f he

theorem exact_radius_iff (he : f.prec ≤ f.emax) (r : ℕ) :
    (∀ z : ℤ, z.natAbs ≤ r → f.IntegerExact z) ↔ r ≤ 2 ^ f.prec := by
  constructor
  · intro h
    by_contra! hr
    exact not_integerExact_succ f (z := (2 ^ f.prec + 1 : ℕ)) rfl
      (h _ (Nat.succ_le_of_lt hr))
  · exact fun hr _ hz => integerExact_of_le f he (hz.trans hr)

private theorem round_self {g : Grid} {m : RoundingMode} {s : Bool} {x r : ℚ}
    (h : g.RoundMag m s x r) (hx : g.Rep x) : r = x := by
  obtain ⟨d, u, hd, hu, rfl | rfl⟩ := h.bounds
  · exact le_antisymm hd.2.1 (hd.2.2 x hx le_rfl)
  · exact le_antisymm (hu.2.2 x hx le_rfl) hu.2.1

variable {F : Interchange}

private theorem abs_cast (z : ℤ) : |(z : ℚ)| = z.natAbs := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem ofRatWith_integer (m : RoundingMode) {z : ℤ} (h : F.fmt.IntegerExact z) :
    (Binary.ofRatWith (F := F) m z).value.datum = .fin (decide (z < 0)) z.natAbs ∧
    (Binary.ofRatWith (F := F) m z).flags = {} := by
  obtain ⟨r, _, hr, _, hv, hf⟩ := Binary.ofRatWith_spec (F := F) m (z : ℚ)
  simp only [Rat.cast_id, abs_cast] at hr hv hf
  have er := round_self hr h.1
  subst r
  constructor
  · simpa only [ite_eq_right (not_lt.mpr h.2), Int.cast_lt_zero] using hv
  · simp only [not_lt.mpr h.2] at hf
    simpa using hf

theorem integerExact_iff_inexact_false (m : RoundingMode) (z : ℤ) :
    F.fmt.IntegerExact z ↔ (Binary.ofRatWith (F := F) m z).flags.inexact = false := by
  constructor
  · intro h
    rw [(ofRatWith_integer m h).2]
  · intro h
    obtain ⟨r, _, hr, _, _, hf⟩ := Binary.ofRatWith_spec (F := F) m (z : ℚ)
    rw [hf] at h
    simp only [Rat.cast_id, abs_cast, decide_eq_false_iff_not, not_or, not_lt, not_not] at h
    rw [h.2] at hr h
    exact ⟨hr.rep, h.1⟩

theorem ofRatWith_integer_inj (m : RoundingMode) {a b : ℤ}
    (ha : F.fmt.IntegerExact a) (hb : F.fmt.IntegerExact b)
    (h : (Binary.ofRatWith (F := F) m a).value = (Binary.ofRatWith (F := F) m b).value) :
    a = b := by
  have hd := congrArg Binary.datum h
  rw [(ofRatWith_integer m ha).1, (ofRatWith_integer m hb).1] at hd
  obtain ⟨hs, hm⟩ := Datum.fin.inj hd
  have : a.natAbs = b.natAbs := by exact_mod_cast hm
  have : a < 0 ↔ b < 0 := by simpa using hs
  omega

-- A larger input cannot round below a representable lower bound.
theorem ofRatWith_safe_unique (he : F.fmt.prec ≤ F.fmt.emax) {a b : ℤ}
    (ha : F.fmt.IntegerSafe a)
    (h : (Binary.ofRatWith (F := F) .nearestTiesToEven a).value =
      (Binary.ofRatWith (F := F) .nearestTiesToEven b).value) : a = b := by
  by_cases hb : b.natAbs ≤ 2 ^ F.fmt.prec
  · exact ofRatWith_integer_inj _ ha.1 (integerExact_of_le _ he hb) h
  have hl : (2 : ℚ) ^ F.fmt.prec ≤ b.natAbs := by
    exact_mod_cast (le_of_not_ge hb)
  have hs : (a.natAbs : ℚ) < 2 ^ F.fmt.prec := by
    exact_mod_cast (integerSafe_iff _ he a).mp ha
  obtain ⟨r, _, hr, _, hv, _⟩ := Binary.ofRatWith_spec (F := F) .nearestTiesToEven (b : ℚ)
  rw [← h, (ofRatWith_integer _ ha.1).1] at hv
  split at hv
  · contradiction
  · have er := (Datum.fin.inj hv).2
    simp only [Rat.cast_id, abs_cast] at hr
    have hrep : F.fmt.grid.Rep ((2 : ℚ) ^ F.fmt.prec) := by
      simpa using rep_small F.fmt le_rfl
    obtain ⟨d, u, hd, hu, rfl | rfl⟩ := hr.bounds
    · exact (hs.not_ge (er.symm ▸ hd.2.2 _ hrep hl)).elim
    · exact (hs.not_ge (er.symm ▸ hl.trans hu.2.1)).elim

-- At the first gap the quantum is two and the lower significand is even.
private theorem midpoint (s : Bool) :
    f.grid.roundMagQ .nearestTiesToEven s (2 ^ f.prec + 1) = 2 ^ f.prec := by
  have hp : (4 : ℚ) ≤ 2 ^ f.prec := by exact_mod_cast four_le f
  have hl : Int.log 2 ((2 : ℚ) ^ f.prec + 1) = (f.prec : ℤ) := by
    apply Grid.log_eq_of_bounds (by positivity)
    · rw [zpow_natCast]; linarith
    · rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one]
      linarith
  have hq : f.grid.qexpQ (2 ^ f.prec + 1) = 1 := by
    rw [Grid.qexpQ_eq _ (by positivity), Grid.qexp, hl]
    have := f.one_le_emax
    have := f.two_le_prec
    simp [Grid.clamp, BinFormat.grid, BinFormat.qmin, BinFormat.emin]
    omega
  let k := 2 * 2 ^ (f.prec - 2)
  have hk : (2 : ℚ) ^ f.prec = (k : ℚ) * 2 := by
    have : 2 ^ f.prec = k * 2 := by unfold k; have := pow_eq_four_mul f; omega
    exact_mod_cast this
  have hd : ⌊((2 : ℚ) ^ f.prec + 1) / 2⌋₊ = k := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> linarith
  have hu : ⌈((2 : ℚ) ^ f.prec + 1) / 2⌉₊ = k + 1 := by
    apply (Nat.ceil_eq_iff (by omega)).mpr
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  have heven : k % 2 = 0 := by simp [k]
  simp only [Grid.roundMagQ, hq, zpow_one, hd, hu, pick, pickBy, heven, ↓reduceIte,
    Nat.cast_add, Nat.cast_one]
  split_ifs <;> linarith

theorem ofRatWith_boundary_collision (he : F.fmt.prec ≤ F.fmt.emax) (s : Bool) :
    (Binary.ofRatWith (F := F) .nearestTiesToEven (Std.signed s (2 ^ F.fmt.prec + 1))).value =
    (Binary.ofRatWith (F := F) .nearestTiesToEven (Std.signed s (2 ^ F.fmt.prec))).value := by
  have hp : (0 : ℚ) < 2 ^ F.fmt.prec := by positivity
  have hp' : (0 : ℚ) < 2 ^ F.fmt.prec + 1 := by positivity
  have hr : F.fmt.grid.roundMagQ .nearestTiesToEven s (2 ^ F.fmt.prec) = 2 ^ F.fmt.prec :=
    round_self (F.fmt.grid.roundMagQ_spec F.fmt.one_le_prec _ _ hp.le)
      (by simpa using rep_small F.fmt le_rfl)
  have hm : ¬ F.fmt.maxFinite < 2 ^ F.fmt.prec := by linarith [next_le_maxFinite F.fmt he]
  have sign (x : ℚ) (hx : 0 < x) : decide (Std.signed s x < 0) = s ∧ |Std.signed s x| = x := by
    cases s <;> simp [Std.signed, hx, not_lt.mpr hx.le, abs_of_pos hx]
  simp only [Binary.ofRatWith, (sign _ hp).1, (sign _ hp).2, (sign _ hp').1, (sign _ hp').2,
    Binary.deliver, deliverQ, abs_of_pos hp, abs_of_pos hp', roundQ, midpoint, hr, hm, ↓reduceIte]

theorem unique_radius_iff (he : F.fmt.prec ≤ F.fmt.emax) (r : ℕ) :
    (∀ a b : ℤ, a.natAbs ≤ r →
      (Binary.ofRatWith (F := F) .nearestTiesToEven a).value =
        (Binary.ofRatWith (F := F) .nearestTiesToEven b).value → a = b) ↔ r < 2 ^ F.fmt.prec := by
  constructor
  · intro h
    by_contra! hr
    let n : ℕ := 2 ^ F.fmt.prec
    have hc := ofRatWith_boundary_collision he false
    have e := h n (n + 1 : ℕ) hr (by simpa [n, Std.signed] using hc.symm)
    omega
  · intro hr a b ha
    exact ofRatWith_safe_unique he ((integerSafe_iff _ he a).mpr (ha.trans_lt hr))

end Silmaril.Proofs.Numeric.Ieee754.Integers
