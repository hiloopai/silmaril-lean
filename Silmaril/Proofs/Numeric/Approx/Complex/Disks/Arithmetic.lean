module

public import Mathlib.Analysis.Complex.Basic
public import Silmaril.Numeric.Approx.Complex.Disks.Defs
public import Silmaril.Numeric.Approx.Complex.Bounds.Thms
public import Silmaril.Numeric.Approx.Literal.Ball.Thms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Numeric.Approx.Complex.Disks

open Silmaril.Numeric.Approx Silmaril.Numeric.Approx.RatDisk

variable {C : Type*} {a b d : RatDisk} {x y : ℂ}

theorem norm_bounds (p : Rect ℚ) :
    (lower p : ℝ) ≤ ‖p.toComplex‖ ∧ ‖p.toComplex‖ ≤ (upper p : ℝ) := by
  constructor
  · simpa [lower] using
      max_le (Complex.abs_re_le_norm p.toComplex) (Complex.abs_im_le_norm p.toComplex)
  · simpa [upper] using Complex.norm_le_abs_re_add_abs_im p.toComplex

theorem store?_sound [GeneralView C] [GeneralExactView C ℚ]
    {c : Rect C} {e : Ball (Rect C) ℚ} (h : store? b c = some e) :
    e.center = c ∧ ∃ p, c.toComplex? = some p ∧
      (read b).points dist ⊆ (Ball.mk p (e.radius : ℝ)).points dist := by
  cases hc : c.exact? (κ := ℚ) with
  | none => simp [store?, hc] at h
  | some q =>
    by_cases hr : b.radius < 0
    · simp [store?, hc, hr] at h
    simp [store?, hc, hr] at h
    subst e
    refine ⟨rfl, q.toComplex, ?_, ?_⟩
    · rw [← Rect.exact?_coherent (κ := ℚ), hc]; rfl
    · apply Ball.subset_dist
      simpa [RatDisk.read, Ball.interpret, dist_eq_norm] using
        add_le_add_left (norm_bounds (b.center.sub q)).2 (b.radius : ℝ)

theorem store?_succeeds [GeneralView C] [GeneralExactView C ℚ] (b : RatDisk) (c : Rect C) :
    (∃ e, store? b c = some e) ↔ 0 ≤ b.radius ∧ IsFinite c.re ∧ IsFinite c.im := by
  rw [← Rect.finite_iff c, ← Rect.exact?_coherent (κ := ℚ)]
  unfold store?
  cases c.exact? (κ := ℚ) <;> by_cases h : b.radius < 0 <;> simp [h, ← not_lt]

theorem recover?_store? [GeneralView C] [GeneralExactView C ℚ]
    {c : Rect C} {e : Ball (Rect C) ℚ} (h : store? b c = some e) :
    ∃ d, recover? e = some d ∧ (read b).points dist ⊆ (read d).points dist := by
  obtain ⟨hc, p, hp, hs⟩ := store?_sound h
  rw [← hc, ← Rect.exact?_coherent (κ := ℚ)] at hp
  cases he : e.center.exact? (κ := ℚ) with
  | none => simp [he] at hp
  | some q =>
    simp [he] at hp
    subst p
    exact ⟨⟨q, e.radius⟩, by simp [recover?, he], hs⟩

theorem literal?_axes [OfScientific C] [Neg C] [GeneralView C] [GeneralExactView C ℚ]
    (l : Rect Literal) {r i : Ball C ℚ}
    (hr : l.re.ball? l.re.notationValue = some r) (hi : l.im.ball? l.im.notationValue = some i) :
    literal? C l = some ⟨⟨r.center, i.center⟩, r.radius + i.radius⟩ := by
  unfold Literal.ball? at hr hi
  unfold literal? store? Rect.exact? Rect.map
  generalize toGeneralExact (κ := ℚ) (l.re.notationValue : C) = u at *
  generalize toGeneralExact (κ := ℚ) (l.im.notationValue : C) = v at *
  rcases u with (_ | (_ | u)) | _ <;> simp at hr
  rcases v with (_ | (_ | v)) | _ <;> simp at hi
  subst r
  subst i
  simp [Rect.finitePair?, upper, Rect.sub, abs_sub_comm]

theorem literal?_sound [OfScientific C] [Neg C] [GeneralView C] [GeneralExactView C ℚ]
    {l : Rect Literal} {e : Ball (Rect C) ℚ} (h : literal? C l = some e) :
    e.center = l.map Literal.notationValue ∧ Rect.containsFinite e (l.map Literal.value) = true := by
  obtain ⟨hc, p, hp, hs⟩ := store?_sound h
  refine ⟨hc, (Rect.containsFinite_iff _ _).mpr ⟨p, (l.map Literal.value).toComplex, hc ▸ hp, rfl, hs ?_⟩⟩
  simp [RatDisk.read, Ball.interpret]

theorem add_mem (hx : x ∈ (read a).points dist) (hy : y ∈ (read b).points dist) :
    x + y ∈ (read (RatDisk.add a b)).points dist := by
  simpa [RatDisk.read, Ball.interpret, RatDisk.add, Ball.add] using Ball.add_mem hx hy

theorem sub_mem (hx : x ∈ (read a).points dist) (hy : y ∈ (read b).points dist) :
    x - y ∈ (read (RatDisk.sub a b)).points dist := by
  have h := (norm_sub_le (x - (read a).center) (y - (read b).center)).trans
    (add_le_add (Ball.mem_iff_norm.mp hx) (Ball.mem_iff_norm.mp hy))
  rw [sub_sub_sub_comm] at h
  simpa [RatDisk.read, Ball.interpret, RatDisk.sub, dist_eq_norm] using h

theorem mul_mem (hx : x ∈ (read a).points dist) (hy : y ∈ (read b).points dist) :
    x * y ∈ (read (RatDisk.mul a b)).points dist := by
  have h := Ball.mul_mem hx hy
  have hr := Ball.mulRadius_mono (norm_nonneg _) (norm_nonneg _)
    (Ball.radius_nonneg hx) (Ball.radius_nonneg hy)
    (norm_bounds a.center).2 (norm_bounds b.center).2 le_rfl le_rfl
  simpa [RatDisk.read, Ball.interpret, RatDisk.mul, Ball.mul, Ball.mulRadius] using
    Ball.widen (a := (read a).mul (read b)) hr h

private theorem normSq_cast (p : Rect ℚ) : (p.normSq : ℝ) = ‖p.toComplex‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, Rect.normSq]

private theorem separated (b : RatDisk) (hb : 0 ≤ b.radius) :
    b.radius ^ 2 < b.center.normSq ↔ (0 : ℂ) ∉ (read b).points dist := by
  rw [Ball.mem_iff_norm, zero_sub, norm_neg, not_le]
  change _ ↔ (b.radius : ℝ) < ‖b.center.toComplex‖
  have hb' : 0 ≤ (b.radius : ℝ) := by exact_mod_cast hb
  rw [← sq_lt_sq₀ hb' (norm_nonneg _), ← normSq_cast, ← Rat.cast_pow, Rat.cast_lt]

theorem gap_bound (b : RatDisk) (hb : 0 ≤ b.radius) (h : (0 : ℂ) ∉ (read b).points dist) :
    0 < (gap b : ℝ) ∧ (gap b : ℝ) ≤ ‖b.center.toComplex‖ - b.radius := by
  rw [Ball.mem_iff_norm, zero_sub, norm_neg, not_le] at h
  change (b.radius : ℝ) < ‖b.center.toComplex‖ at h
  have hb' : 0 ≤ (b.radius : ℝ) := by exact_mod_cast hb
  obtain ⟨hl, hu⟩ := norm_bounds b.center
  have hd : 0 < (upper b.center : ℝ) + b.radius := by linarith
  have hm := mul_le_mul_of_nonneg_left hu (sub_pos.mpr h).le
  simp only [gap, Rat.cast_max, Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_pow, normSq_cast]
  constructor
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    exact div_pos (sub_pos.mpr ((sq_lt_sq₀ hb' (norm_nonneg _)).mpr h)) hd
  · refine max_le (sub_le_sub_right hl _) ((div_le_iff₀ hd).mpr ?_)
    nlinarith only [hm]

theorem div?_succeeds (a b : RatDisk) :
    (∃ d, RatDisk.div? a b = some d) ↔
      0 ≤ a.radius ∧ 0 ≤ b.radius ∧ (0 : ℂ) ∉ (read b).points dist := by
  by_cases hb : 0 ≤ b.radius
  · rw [← separated b hb]
    unfold RatDisk.div?
    split
    · simp only [reduceCtorEq, exists_false, false_iff]
      grind
    · rename_i h
      push Not at h
      have hn : b.center ≠ 0 := by
        intro he
        have hh := h.2.2
        rw [he] at hh
        change b.radius ^ 2 < (0 : ℚ) * 0 + 0 * 0 at hh
        linarith [sq_nonneg b.radius]
      simp [Rect.scaledDiv?_eq _ _ hn, h.1, hb, h.2.2]
  · simp [RatDisk.div?, hb, lt_of_not_ge hb]

private theorem quotient_bound {u v q : ℂ} {r s U g : ℝ}
    (hx : ‖x - u‖ ≤ r) (hy : ‖y - v‖ ≤ s) (hg : 0 < g) (hl : g ≤ ‖v‖ - s)
    (hq : q * v = u) (hu : ‖q‖ ≤ U) :
    y ≠ 0 ∧ ‖x / y - q‖ ≤ (r + U * s) / g := by
  have hy' : g ≤ ‖y‖ := by
    have := norm_sub_norm_le v y
    rw [norm_sub_rev] at this
    linarith
  have hn : y ≠ 0 := norm_pos_iff.mp (hg.trans_le hy')
  have hd : x / y - q = ((x - u) - q * (y - v)) / y := by
    rw [← hq]
    field_simp
    ring
  have hh : ‖(x - u) - q * (y - v)‖ ≤ r + U * s := by
    refine (norm_sub_le _ _).trans (add_le_add hx ?_)
    rw [norm_mul]
    exact mul_le_mul hu hy (norm_nonneg _) ((norm_nonneg _).trans hu)
  refine ⟨hn, ?_⟩
  rw [hd, norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hh) hh hg hy'

theorem div?_mem (h : RatDisk.div? a b = some d)
    (hx : x ∈ (read a).points dist) (hy : y ∈ (read b).points dist) :
    y ≠ 0 ∧ x / y ∈ (read d).points dist := by
  obtain ⟨ha, hb, hg⟩ := (div?_succeeds a b).mp ⟨d, h⟩
  obtain ⟨hg', hl⟩ := gap_bound b hb hg
  have hv : b.center.toComplex ≠ 0 := by
    have hb' : 0 ≤ (b.radius : ℝ) := by exact_mod_cast hb
    apply norm_pos_iff.mp
    linarith
  cases he : a.center.scaledDiv? b.center with
  | none => simp [RatDisk.div?, he] at h
  | some q =>
    have hq := Rect.eval_correct .div he
    change q.toComplex = a.center.toComplex / b.center.toComplex at hq
    simp [RatDisk.div?, he, ha.not_gt, hb.not_gt, ((separated b hb).mpr hg).not_ge] at h
    subst d
    have H := quotient_bound (Ball.mem_iff_norm.mp hx) (Ball.mem_iff_norm.mp hy) hg' hl
      ((eq_div_iff hv).mp hq) (norm_bounds q).2
    simpa [RatDisk.read, Ball.interpret, dist_eq_norm] using H

end Silmaril.Proofs.Numeric.Approx.Complex.Disks
