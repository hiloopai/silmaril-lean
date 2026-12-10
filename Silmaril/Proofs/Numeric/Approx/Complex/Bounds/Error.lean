module

public import Silmaril.Numeric.Approx.Complex.Bounds.Defs
public import Silmaril.Numeric.Approx.Complex.Thms
public import Silmaril.Numeric.Approx.Ball.Thms
public import Silmaril.Numeric.Approx.Formats.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Complex.Bounds

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Rect Ieee754

variable {α ι : Type*}

theorem mem_disk {a b : Ball ℝ ℝ} {p : ℂ}
    (hr : p.re ∈ a.points dist) (hi : p.im ∈ b.points dist) :
    p ∈ (disk a b).points dist := by
  rw [Ball.mem_points, Real.dist_eq] at hr hi
  rw [Ball.mem_iff_norm, Complex.norm_def, Complex.normSq_apply]
  apply Real.sqrt_le_sqrt
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hi 2
  simpa [disk, ← pow_two, sq_abs] using add_le_add h₁ h₂

theorem disk_projections {b : Ball ℂ ℝ} {p : ℂ} (h : p ∈ b.points dist) :
    p.re ∈ (Ball.mk b.center.re b.radius).points dist ∧
      p.im ∈ (Ball.mk b.center.im b.radius).points dist := by
  rw [Ball.mem_iff_norm] at h
  simp only [Ball.mem_points, Real.dist_eq]
  exact ⟨(Complex.abs_re_le_norm (p - b.center)).trans h,
    (Complex.abs_im_le_norm (p - b.center)).trans h⟩

theorem contains_iff (b : Ball (Rect ℚ) ℚ) (p : Rect ℚ) :
    Rect.contains b p = true ↔ p.toComplex ∈ (b.interpret Rect.toComplex).points dist := by
  rw [Rect.contains, decide_eq_true_eq, Ball.mem_iff_norm]
  change _ ↔ ‖p.toComplex - b.center.toComplex‖ ≤ (b.radius : ℝ)
  rw [← Rect.toComplex_sub]
  generalize p.sub b.center = z
  have hs : ‖z.toComplex‖ ^ 2 = (z.normSq : ℝ) := by
    simp [Complex.sq_norm, Complex.normSq_apply, Rect.normSq]
  by_cases hr : 0 ≤ b.radius
  · have hr' : 0 ≤ (b.radius : ℝ) := by exact_mod_cast hr
    rw [← sq_le_sq₀ (norm_nonneg _) hr', hs]
    simp only [hr, true_and, ← Rat.cast_pow, Rat.cast_le]
  · have hr' : ¬0 ≤ (b.radius : ℝ) := by exact_mod_cast hr
    exact iff_of_false (fun h => hr h.1) (fun h => hr' ((norm_nonneg _).trans h))

theorem containsFinite_iff {β R : Type*} [RealView R] [ExactView R ℚ]
    [GeneralView α] [GeneralExactView α ℚ] [GeneralView β] [GeneralExactView β ℚ]
    (b : Ball (Rect α) R) (p : Rect β) :
    containsFinite b p = true ↔ ∃ c x, b.center.toComplex? = some c ∧
      p.toComplex? = some x ∧ x ∈ (Ball.mk c (toReal b.radius)).points dist := by
  rw [← b.center.exact?_coherent (κ := ℚ), ← p.exact?_coherent (κ := ℚ)]
  unfold containsFinite
  cases b.center.exact? (κ := ℚ) <;> cases p.exact? (κ := ℚ) <;>
    simp [contains_iff, Ball.interpret, ExactView.coherent (κ := ℚ) b.radius]

theorem lift_error [GeneralView α] {run : ι → Option α}
    {allowed : ι → Prop} {target budget : ι → ℚ}
    (h : Formats.ErrorContract run allowed target budget) (i : Rect ι)
    (hr : allowed i.re) (hi : allowed i.im) :
    ∃ y : Rect α, ∃ c : ℂ, run i.re = some y.re ∧ run i.im = some y.im ∧
      y.toComplex? = some c ∧ (i.map target).toComplex ∈
        (disk ⟨c.re, budget i.re⟩ ⟨c.im, budget i.im⟩).points dist := by
  obtain ⟨yr, cr, er, vr, br⟩ := h.real hr
  obtain ⟨yi, ci, ei, vi, bi⟩ := h.real hi
  refine ⟨⟨yr, yi⟩, ⟨cr, ci⟩, er, ei, (Rect.toComplex?_eq_some _ _).mpr ⟨vr, vi⟩, ?_⟩
  apply mem_disk
  · simpa [Ball.mem_points, Real.dist_eq, Rect.map, abs_sub_comm] using br
  · simpa [Ball.mem_points, Real.dist_eq, Rect.map, abs_sub_comm] using bi

private theorem signed_mag (x : ℚ) : Std.signed (decide (x < 0)) |x| = x := by
  by_cases h : x < 0
  · simp [Std.signed, h, abs_of_neg h]
  · simp [Std.signed, h, abs_of_nonneg (le_of_not_gt h)]

theorem round_exact (F : Std.Interchange) (m : RoundingMode) (q : Rect ℚ)
    (hr : (Formats.Floating.binary F.fmt).Contains q.re)
    (hi : (Formats.Floating.binary F.fmt).Contains q.im) :
    let y := q.roundWith F m
    (y.map Result.value).exact? = some q ∧ y.re.flags = {} ∧ y.im.flags = {} := by
  obtain ⟨ar, fr⟩ := Formats.binary_exact m hr
  obtain ⟨ai, fi⟩ := Formats.binary_exact m hi
  refine ⟨?_, fr, fi⟩
  change (Rect.mk (Formats.datumExact (Binary.ofRatWith (F := F) m q.re).value.datum)
    (Formats.datumExact (Binary.ofRatWith (F := F) m q.im).value.datum)).finitePair? = some q
  rw [ar, ai]
  simp only [Formats.datumExact, signed_mag]
  rfl

theorem round_error (F : Std.Interchange) (q : Rect ℚ) (h : q.inRange F) :
    ∃ c, ((q.roundWith F .nearestTiesToEven).map Result.value).toComplex? = some c ∧
      q.toComplex ∈ (Ball.mk c (q.radius F)).points dist := by
  obtain ⟨⟨x, y⟩, c, hx, hy, hv, he⟩ := lift_error (Formats.binary_error F) q h.1 h.2
  cases Option.some.inj hx
  cases Option.some.inj hy
  exact ⟨c, hv, he⟩

theorem eval_correct (op : Op) {a b q : Rect ℚ} (h : op.eval? a b = some q) :
    q.toComplex = op.target a.toComplex b.toComplex := by
  cases op with
  | div =>
    have hn : b ≠ 0 := by rintro rfl; simp [Op.eval?] at h
    have he := a.scaledDiv?_correct b hn
    change a.scaledDiv? b = some q at h
    simpa [h, Op.target] using he
  | add | sub | mul =>
    cases Option.some.inj h
    simp [Op.target]

theorem run_error [GeneralView α] [GeneralExactView α ℚ] (op : Op) (F : Std.Interchange)
    {z w : Rect α} {a b q : Rect ℚ} (hz : z.exact? = some a) (hw : w.exact? = some b)
    (he : op.eval? a b = some q) (hr : q.inRange F) :
    ∃ y c, op.run? F .nearestTiesToEven z w = some y ∧
      (y.map Result.value).toComplex? = some c ∧
      op.target a.toComplex b.toComplex ∈ (Ball.mk c (q.radius F)).points dist := by
  obtain ⟨c, hv, hd⟩ := round_error F q hr
  refine ⟨_, c, ?_, hv, ?_⟩
  · simp [Op.run?, hz, hw, he]
  · rw [← eval_correct op he]
    exact hd

end Silmaril.Proofs.Numeric.Approx.Complex.Bounds
