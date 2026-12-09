module

public import Silmaril.Data.TimeSeries.Grid.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open Silmaril.Data.TimeSeries
open Silmaril.Data.TimeSeries.Grid

namespace Silmaril.Proofs.Data.TimeSeries.Grid

section RealFloor

theorem floorIndex_eq_iff (g : PosTickGrid ℝ) (t : ℝ) (k : ℤ) :
    g.floorIndex t = k ↔ g.atInt k ≤ t ∧ t < g.atInt (k + 1) := by
  rw [PosTickGrid.floorIndex, Int.floor_eq_iff]
  have hpos : 0 < g.step := g.step_pos
  simp only [TickGrid.atInt, zsmul_eq_mul, Int.cast_add, Int.cast_one]
  constructor
  · rintro ⟨hlo, hhi⟩
    have h1 : (k : ℝ) * g.step ≤ t - g.origin := (le_div_iff₀ hpos).mp hlo
    have h2 : t - g.origin < ((k : ℝ) + 1) * g.step := (div_lt_iff₀ hpos).mp hhi
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    constructor
    · exact (le_div_iff₀ hpos).mpr (by linarith)
    · exact (div_lt_iff₀ hpos).mpr (by linarith)

theorem floorTime_le (g : PosTickGrid ℝ) (t : ℝ) : g.floorTime t ≤ t :=
  ((floorIndex_eq_iff g t (g.floorIndex t)).mp rfl).1

theorem lt_atInt_floorIndex_succ (g : PosTickGrid ℝ) (t : ℝ) :
    t < g.atInt (g.floorIndex t + 1) :=
  ((floorIndex_eq_iff g t (g.floorIndex t)).mp rfl).2

theorem lt_floorTime_add_step (g : PosTickGrid ℝ) (t : ℝ) : t < g.floorTime t + g.step := by
  have h := lt_atInt_floorIndex_succ g t
  simp only [PosTickGrid.floorTime, TickGrid.atInt, zsmul_eq_mul, Int.cast_add,
    Int.cast_one] at h ⊢
  linarith

theorem floorOffset_nonneg (g : PosTickGrid ℝ) (t : ℝ) : 0 ≤ g.floorOffset t :=
  sub_nonneg.mpr (floorTime_le g t)

theorem floorOffset_lt_step (g : PosTickGrid ℝ) (t : ℝ) : g.floorOffset t < g.step := by
  have h := lt_floorTime_add_step g t
  unfold PosTickGrid.floorOffset
  linarith

theorem abs_floorTime_sub_lt (g : PosTickGrid ℝ) (t : ℝ) : |g.floorTime t - t| < g.step := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (floorTime_le g t))]
  exact floorOffset_lt_step g t

theorem floorIndex_atInt (g : PosTickGrid ℝ) (k : ℤ) : g.floorIndex (g.atInt k) = k := by
  rw [floorIndex_eq_iff]
  refine ⟨le_rfl, ?_⟩
  simp only [TickGrid.atInt, zsmul_eq_mul, Int.cast_add, Int.cast_one]
  linarith [g.step_pos]

theorem floorIndex_atNat (g : PosTickGrid ℝ) (k : ℕ) : g.floorIndex (g.atNat k) = (k : ℤ) := by
  have h : g.atNat k = g.atInt (k : ℤ) := by simp [TickGrid.atNat, TickGrid.atInt]
  rw [h, floorIndex_atInt]

theorem floorTime_eq_self_iff (g : PosTickGrid ℝ) (t : ℝ) :
    g.floorTime t = t ↔ g.OnGrid t := by
  constructor
  · intro h
    exact ⟨g.floorIndex t, h⟩
  · rintro ⟨k, rfl⟩
    rw [PosTickGrid.floorTime, floorIndex_atInt]

theorem floorOffset_eq_zero_iff (g : PosTickGrid ℝ) (t : ℝ) :
    g.floorOffset t = 0 ↔ g.OnGrid t := by
  rw [PosTickGrid.floorOffset, sub_eq_zero, eq_comm, floorTime_eq_self_iff]

theorem exactIndex?_eq_some_iff (g : PosTickGrid ℝ) (t : ℝ) (k : ℤ) :
    g.exactIndex? t = some k ↔ g.atInt k = t := by
  unfold PosTickGrid.exactIndex?
  split_ifs with h
  · constructor
    · intro hk
      cases hk
      exact h
    · intro hk
      have hidx : g.floorIndex t = k := by rw [← hk, floorIndex_atInt]
      simp [hidx]
  · constructor
    · intro hk; cases hk
    · intro hk
      exact False.elim (h ((floorTime_eq_self_iff g t).mpr ⟨k, hk⟩))

theorem exactIndex?_eq_none_iff (g : PosTickGrid ℝ) (t : ℝ) :
    g.exactIndex? t = none ↔ ¬ g.OnGrid t := by
  unfold PosTickGrid.exactIndex?
  rw [← floorTime_eq_self_iff]
  split_ifs with h <;> simp [h]

theorem floorIndex_midpoint (g : PosTickGrid ℝ) (k : ℤ) :
    g.floorIndex (g.atInt k + g.step / 2) = k := by
  rw [floorIndex_eq_iff]
  simp only [TickGrid.atInt, zsmul_eq_mul, Int.cast_add, Int.cast_one]
  constructor <;> linarith [g.step_pos]

theorem floorIndex_neg_unit (g : PosTickGrid ℝ) {t : ℝ}
    (hlo : g.origin - g.step ≤ t) (hhi : t < g.origin) :
    g.floorIndex t = -1 := by
  rw [floorIndex_eq_iff]
  simp only [TickGrid.atInt, zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_add_cancel,
    Int.cast_zero, zero_mul, add_zero]
  constructor <;> linarith

theorem floorIndex_add_zsmul (g : PosTickGrid ℝ) (t : ℝ) (m : ℤ) :
    g.floorIndex (t + m • g.step) = g.floorIndex t + m := by
  rw [floorIndex_eq_iff]
  have hlo := floorTime_le g t
  have hhi := lt_atInt_floorIndex_succ g t
  simp only [PosTickGrid.floorTime, TickGrid.atInt, zsmul_eq_mul, Int.cast_add,
    Int.cast_one] at hlo hhi ⊢
  constructor <;> linarith

theorem floorTime_add_zsmul (g : PosTickGrid ℝ) (t : ℝ) (m : ℤ) :
    g.floorTime (t + m • g.step) = g.floorTime t + m • g.step := by
  rw [PosTickGrid.floorTime, floorIndex_add_zsmul]
  simp only [PosTickGrid.floorTime, TickGrid.atInt, zsmul_eq_mul, Int.cast_add]
  ring

theorem floorIndex_mono (g : PosTickGrid ℝ) : Monotone g.floorIndex := by
  intro a b hab
  have h : (a - g.origin) / g.step ≤ (b - g.origin) / g.step :=
    div_le_div_of_nonneg_right (sub_le_sub_right hab g.origin) g.step_pos.le
  exact Int.floor_mono h

theorem floorTime_mono (g : PosTickGrid ℝ) : Monotone g.floorTime := by
  intro a b hab
  have hk : g.floorIndex a ≤ g.floorIndex b := floorIndex_mono g hab
  simp only [PosTickGrid.floorTime, TickGrid.atInt, zsmul_eq_mul]
  have hkR : (g.floorIndex a : ℝ) ≤ (g.floorIndex b : ℝ) := Int.cast_le.mpr hk
  nlinarith [g.step_pos]

theorem ofUniform_atInt_zero (u : Quantization.Uniform) (k : ℤ) :
    (PosTickGrid.ofUniform u 0).atInt k = u.decode k := by
  simp [PosTickGrid.ofUniform, TickGrid.atInt, Quantization.Uniform.decode]

end RealFloor

section IntEdiv

theorem edivTime_add_edivOffset (g : PosTickGrid ℤ) (t : ℤ) :
    g.edivTime t + g.edivOffset t = t := by
  unfold PosTickGrid.edivTime PosTickGrid.edivIndex PosTickGrid.edivOffset TickGrid.atInt
  simp only [zsmul_eq_mul, Int.cast_id]
  have h : (t - g.origin).ediv g.step * g.step + (t - g.origin).emod g.step = t - g.origin := by
    rw [mul_comm]
    exact Int.mul_ediv_add_emod (t - g.origin) g.step
  linarith

theorem edivOffset_nonneg (g : PosTickGrid ℤ) (t : ℤ) : 0 ≤ g.edivOffset t :=
  Int.emod_nonneg (t - g.origin) g.step_pos.ne'

theorem edivOffset_lt_step (g : PosTickGrid ℤ) (t : ℤ) : g.edivOffset t < g.step :=
  Int.emod_lt_of_pos (t - g.origin) g.step_pos

theorem edivTime_le (g : PosTickGrid ℤ) (t : ℤ) : g.edivTime t ≤ t := by
  have h1 := edivTime_add_edivOffset g t
  have h2 := edivOffset_nonneg g t
  linarith

theorem lt_edivTime_add_step (g : PosTickGrid ℤ) (t : ℤ) : t < g.edivTime t + g.step := by
  have h1 := edivTime_add_edivOffset g t
  have h2 := edivOffset_lt_step g t
  linarith

theorem edivIndex_eq_iff (g : PosTickGrid ℤ) (t k : ℤ) :
    g.edivIndex t = k ↔ g.atInt k ≤ t ∧ t < g.atInt (k + 1) := by
  have hpos := g.step_pos
  have hdecomp := edivTime_add_edivOffset g t
  have hrem0 := edivOffset_nonneg g t
  have hrem1 := edivOffset_lt_step g t
  simp only [PosTickGrid.edivTime, TickGrid.atInt, zsmul_eq_mul, Int.cast_id] at hdecomp ⊢
  constructor
  · intro hk
    rw [hk] at hdecomp
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : g.edivIndex t + 1 ≤ k := hlt
      nlinarith
    · have hle : k + 1 ≤ g.edivIndex t := hgt
      nlinarith

theorem edivIndex_atInt (g : PosTickGrid ℤ) (k : ℤ) : g.edivIndex (g.atInt k) = k := by
  rw [edivIndex_eq_iff]
  refine ⟨le_rfl, ?_⟩
  simp only [TickGrid.atInt, zsmul_eq_mul, Int.cast_id]
  linarith [g.step_pos]

theorem edivIndex_atNat (g : PosTickGrid ℤ) (k : ℕ) : g.edivIndex (g.atNat k) = (k : ℤ) := by
  have h : g.atNat k = g.atInt (k : ℤ) := by simp [TickGrid.atNat, TickGrid.atInt]
  rw [h, edivIndex_atInt]

theorem edivOffset_atInt (g : PosTickGrid ℤ) (k : ℤ) : g.edivOffset (g.atInt k) = 0 := by
  have h := edivTime_add_edivOffset g (g.atInt k)
  rw [PosTickGrid.edivTime, edivIndex_atInt] at h
  linarith

theorem edivTime_eq_self_iff (g : PosTickGrid ℤ) (t : ℤ) :
    g.edivTime t = t ↔ g.OnGrid t := by
  constructor
  · intro h
    exact ⟨g.edivIndex t, h⟩
  · rintro ⟨k, rfl⟩
    rw [PosTickGrid.edivTime, edivIndex_atInt]

theorem edivExactIndex?_eq_some_iff (g : PosTickGrid ℤ) (t k : ℤ) :
    g.edivExactIndex? t = some k ↔ g.atInt k = t := by
  have hdecomp := edivTime_add_edivOffset g t
  unfold PosTickGrid.edivExactIndex?
  split_ifs with h
  · constructor
    · intro hk
      cases hk
      rw [h, add_zero] at hdecomp
      exact hdecomp
    · intro hk
      have hidx : g.edivIndex t = k := by rw [← hk, edivIndex_atInt]
      simp [hidx]
  · constructor
    · intro hk; cases hk
    · intro hk
      rw [← hk, edivOffset_atInt] at h
      exact False.elim (h rfl)

theorem edivExactIndex?_eq_none_iff (g : PosTickGrid ℤ) (t : ℤ) :
    g.edivExactIndex? t = none ↔ ¬ g.OnGrid t := by
  have hdecomp := edivTime_add_edivOffset g t
  unfold PosTickGrid.edivExactIndex?
  split_ifs with h
  · simp only [false_iff, not_not]
    rw [h, add_zero] at hdecomp
    exact ⟨g.edivIndex t, hdecomp⟩
  · simp only [true_iff]
    rintro ⟨k, rfl⟩
    exact h (edivOffset_atInt g k)

theorem edivIndex_neg_unit (g : PosTickGrid ℤ) {t : ℤ}
    (hlo : g.origin - g.step ≤ t) (hhi : t < g.origin) :
    g.edivIndex t = -1 := by
  rw [edivIndex_eq_iff]
  simp only [TickGrid.atInt, zsmul_eq_mul, Int.cast_id]
  constructor <;> linarith

theorem edivIndex_add_mul (g : PosTickGrid ℤ) (t m : ℤ) :
    g.edivIndex (t + m * g.step) = g.edivIndex t + m := by
  rw [edivIndex_eq_iff]
  have hlo := edivTime_le g t
  have hhi := lt_edivTime_add_step g t
  simp only [PosTickGrid.edivTime, TickGrid.atInt, zsmul_eq_mul, Int.cast_id] at hlo hhi ⊢
  constructor <;> nlinarith

theorem edivIndex_mono (g : PosTickGrid ℤ) : Monotone g.edivIndex := by
  intro a b hab
  have hlo := edivTime_le g a
  have hhi := lt_edivTime_add_step g b
  simp only [PosTickGrid.edivTime, TickGrid.atInt, zsmul_eq_mul, Int.cast_id] at hlo hhi
  by_contra hlt
  have hle : g.edivIndex b + 1 ≤ g.edivIndex a := lt_of_not_ge hlt
  nlinarith [g.step_pos]

theorem edivTime_mono (g : PosTickGrid ℤ) : Monotone g.edivTime := by
  intro a b hab
  have hk := edivIndex_mono g hab
  simp only [PosTickGrid.edivTime, TickGrid.atInt, zsmul_eq_mul, Int.cast_id]
  nlinarith [g.step_pos]

end IntEdiv

section IntToReal

theorem toReal_atInt (g : PosTickGrid ℤ) (k : ℤ) :
    g.toReal.atInt k = (g.atInt k : ℝ) := by
  simp [PosTickGrid.toReal, TickGrid.atInt, zsmul_eq_mul]

theorem toReal_atNat (g : PosTickGrid ℤ) (k : ℕ) :
    g.toReal.atNat k = (g.atNat k : ℝ) := by
  simp [PosTickGrid.toReal, TickGrid.atNat]

theorem toReal_floorIndex (g : PosTickGrid ℤ) (t : ℤ) :
    g.toReal.floorIndex (t : ℝ) = g.edivIndex t := by
  rw [floorIndex_eq_iff, toReal_atInt, toReal_atInt]
  have h := (edivIndex_eq_iff g t (g.edivIndex t)).mp rfl
  exact ⟨Int.cast_le.mpr h.1, Int.cast_lt.mpr h.2⟩

theorem toReal_floorTime (g : PosTickGrid ℤ) (t : ℤ) :
    g.toReal.floorTime (t : ℝ) = (g.edivTime t : ℝ) := by
  rw [PosTickGrid.floorTime, toReal_floorIndex, toReal_atInt]
  rfl

theorem toReal_floorOffset (g : PosTickGrid ℤ) (t : ℤ) :
    g.toReal.floorOffset (t : ℝ) = (g.edivOffset t : ℝ) := by
  rw [PosTickGrid.floorOffset, toReal_floorTime]
  have h := edivTime_add_edivOffset g t
  have hR : (g.edivTime t : ℝ) + (g.edivOffset t : ℝ) = (t : ℝ) := by exact_mod_cast h
  linarith

end IntToReal

section SeriesDiscretize

variable {n : ℕ} {Value : Type*}

theorem discretizeRealTime_of_onGrid (g : PosTickGrid ℝ) (s : Series n ℝ Value)
    (h : ∀ i, g.OnGrid (s.timestamps i)) :
    g.discretizeRealTime s = s := by
  apply congrArg Series.mk
  funext i
  change Observation.mk (g.floorTime (s.timestamps i)) (s.values i) = s.get i
  rw [(floorTime_eq_self_iff g (s.timestamps i)).mpr (h i)]
  rfl

theorem discretizeIntTime_of_onGrid (g : PosTickGrid ℤ) (s : Series n ℤ Value)
    (h : ∀ i, g.OnGrid (s.timestamps i)) :
    g.discretizeIntTime s = s := by
  apply congrArg Series.mk
  funext i
  change Observation.mk (g.edivTime (s.timestamps i)) (s.values i) = s.get i
  rw [(edivTime_eq_self_iff g (s.timestamps i)).mpr (h i)]
  rfl

theorem discretizeRealTime_collision (g : PosTickGrid ℝ) (s : Series n ℝ Value)
    {i j : Fin n} (hbin : g.floorIndex (s.timestamps i) = g.floorIndex (s.timestamps j)) :
    (g.discretizeRealTime s).timestamps i = (g.discretizeRealTime s).timestamps j ∧
      (g.discretizeRealTime s).values i = s.values i ∧
      (g.discretizeRealTime s).values j = s.values j := by
  refine ⟨?_, rfl, rfl⟩
  change g.floorTime (s.timestamps i) = g.floorTime (s.timestamps j)
  rw [PosTickGrid.floorTime, PosTickGrid.floorTime, hbin]

theorem discretizeIntTime_collision (g : PosTickGrid ℤ) (s : Series n ℤ Value)
    {i j : Fin n} (hbin : g.edivIndex (s.timestamps i) = g.edivIndex (s.timestamps j)) :
    (g.discretizeIntTime s).timestamps i = (g.discretizeIntTime s).timestamps j ∧
      (g.discretizeIntTime s).values i = s.values i ∧
      (g.discretizeIntTime s).values j = s.values j := by
  refine ⟨?_, rfl, rfl⟩
  change g.edivTime (s.timestamps i) = g.edivTime (s.timestamps j)
  rw [PosTickGrid.edivTime, PosTickGrid.edivTime, hbin]

theorem discretizeRealIndex_toReal (g : PosTickGrid ℤ) (s : Series n ℤ Value) :
    g.toReal.discretizeRealIndex (s.mapTime (Int.cast : ℤ → ℝ)) = g.discretizeIntIndex s := by
  apply congrArg Series.mk
  funext i
  change Observation.mk (g.toReal.floorIndex (s.timestamps i : ℝ)) (s.values i) =
    Observation.mk (g.edivIndex (s.timestamps i)) (s.values i)
  rw [toReal_floorIndex]

theorem discretizeRealTime_toReal (g : PosTickGrid ℤ) (s : Series n ℤ Value) :
    g.toReal.discretizeRealTime (s.mapTime (Int.cast : ℤ → ℝ)) =
      (g.discretizeIntTime s).mapTime (Int.cast : ℤ → ℝ) := by
  apply congrArg Series.mk
  funext i
  change Observation.mk (g.toReal.floorTime (s.timestamps i : ℝ)) (s.values i) =
    Observation.mk ((g.edivTime (s.timestamps i) : ℝ)) (s.values i)
  rw [toReal_floorTime]

end SeriesDiscretize

end Silmaril.Proofs.Data.TimeSeries.Grid
