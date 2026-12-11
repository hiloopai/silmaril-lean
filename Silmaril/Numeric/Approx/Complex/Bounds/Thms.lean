module

public import Silmaril.Numeric.Approx.Complex.Bounds.Defs
public import Silmaril.Numeric.Approx.Complex.Thms
public import Silmaril.Numeric.Approx.Ball.Thms
public import Silmaril.Numeric.Approx.Formats.Thms
import Silmaril.Proofs.Numeric.Approx.Complex.Bounds.Error

public section

namespace Silmaril.Numeric.Approx.Rect

open Ieee754

variable {α ι : Type*}

@[simp] theorem exact?_f32 (z : Rect Binary32) : z.f32.exact? (κ := ℚ) = z.exact? := rfl
@[simp] theorem exact?_f64 (z : Rect Binary64) : z.f64.exact? (κ := ℚ) = z.exact? := rfl

theorem mem_disk {a b : Ball ℝ ℝ} {p : ℂ}
    (hr : p.re ∈ a.points dist) (hi : p.im ∈ b.points dist) :
    p ∈ (disk a b).points dist :=
  Proofs.Numeric.Approx.Complex.Bounds.mem_disk hr hi

theorem disk_projections {b : Ball ℂ ℝ} {p : ℂ} (h : p ∈ b.points dist) :
    p.re ∈ (Ball.mk b.center.re b.radius).points dist ∧
      p.im ∈ (Ball.mk b.center.im b.radius).points dist :=
  Proofs.Numeric.Approx.Complex.Bounds.disk_projections h

theorem contains_iff (b : Ball (Rect ℚ) ℚ) (p : Rect ℚ) :
    Rect.contains b p = true ↔ p.toComplex ∈ (b.interpret Rect.toComplex).points dist :=
  Proofs.Numeric.Approx.Complex.Bounds.contains_iff b p

theorem containsFinite_iff {β R : Type*} [RealView R] [ExactView R ℚ]
    [GeneralView α] [GeneralExactView α ℚ] [GeneralView β] [GeneralExactView β ℚ]
    (b : Ball (Rect α) R) (p : Rect β) :
    containsFinite b p = true ↔ ∃ c x, b.center.toComplex? = some c ∧
      p.toComplex? = some x ∧ x ∈ (Ball.mk c (toReal b.radius)).points dist :=
  Proofs.Numeric.Approx.Complex.Bounds.containsFinite_iff b p

theorem lift_error [GeneralView α] {run : ι → Option α}
    {allowed : ι → Prop} {target budget : ι → ℚ}
    (h : Formats.ErrorContract run allowed target budget) (i : Rect ι)
    (hr : allowed i.re) (hi : allowed i.im) :
    ∃ y : Rect α, ∃ c : ℂ, run i.re = some y.re ∧ run i.im = some y.im ∧
      y.toComplex? = some c ∧ (i.map target).toComplex ∈
        (disk ⟨c.re, budget i.re⟩ ⟨c.im, budget i.im⟩).points dist :=
  Proofs.Numeric.Approx.Complex.Bounds.lift_error h i hr hi

theorem round_exact (F : Std.Interchange) (m : RoundingMode) (q : Rect ℚ)
    (hr : (Formats.Floating.binary F.fmt).Contains q.re)
    (hi : (Formats.Floating.binary F.fmt).Contains q.im) :
    let y := q.roundWith F m
    (y.map Result.value).exact? = some q ∧ y.re.flags = {} ∧ y.im.flags = {} :=
  Proofs.Numeric.Approx.Complex.Bounds.round_exact F m q hr hi

theorem round_error (F : Std.Interchange) (q : Rect ℚ) (h : q.inRange F) :
    ∃ c, ((q.roundWith F .nearestTiesToEven).map Result.value).toComplex? = some c ∧
      q.toComplex ∈ (Ball.mk c (q.radius F)).points dist :=
  Proofs.Numeric.Approx.Complex.Bounds.round_error F q h

theorem eval?_none (op : Op) (a b : Rect ℚ) : op.eval? a b = none ↔ op = .div ∧ b = 0 := by
  cases op <;> simp [Op.eval?, scaledDiv?]

theorem eval_correct (op : Op) {a b q : Rect ℚ} (h : op.eval? a b = some q) :
    q.toComplex = op.target a.toComplex b.toComplex :=
  Proofs.Numeric.Approx.Complex.Bounds.eval_correct op h

theorem run_error [GeneralView α] [GeneralExactView α ℚ] (op : Op) (F : Std.Interchange)
    {z w : Rect α} {a b q : Rect ℚ} (hz : z.exact? = some a) (hw : w.exact? = some b)
    (he : op.eval? a b = some q) (hr : q.inRange F) :
    ∃ y c, op.run? F .nearestTiesToEven z w = some y ∧
      (y.map Result.value).toComplex? = some c ∧
      op.target a.toComplex b.toComplex ∈ (Ball.mk c (q.radius F)).points dist :=
  Proofs.Numeric.Approx.Complex.Bounds.run_error op F hz hw he hr

end Silmaril.Numeric.Approx.Rect
