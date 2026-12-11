module

public import Mathlib.Analysis.Complex.Basic
public import Silmaril.Numeric.Approx.Complex.Disks.Defs
public import Silmaril.Numeric.Approx.Complex.Bounds.Thms
public import Silmaril.Numeric.Approx.Literal.Ball.Thms
import Silmaril.Proofs.Numeric.Approx.Complex.Disks.Arithmetic

/-! Closed-disk laws for finite arithmetic and literal storage. -/

public section

namespace Silmaril.Numeric.Approx.RatDisk

variable {C : Type*} {a b d : RatDisk} {x y : ℂ}

theorem norm_bounds (p : Rect ℚ) :
    (lower p : ℝ) ≤ ‖p.toComplex‖ ∧ ‖p.toComplex‖ ≤ (upper p : ℝ) :=
  Proofs.Numeric.Approx.Complex.Disks.norm_bounds p

theorem store?_sound [GeneralView C] [GeneralExactView C ℚ]
    {c : Rect C} {e : Ball (Rect C) ℚ} (h : store? b c = some e) :
    e.center = c ∧ ∃ p, c.toComplex? = some p ∧
      (read b).points dist ⊆ (Ball.mk p (e.radius : ℝ)).points dist :=
  Proofs.Numeric.Approx.Complex.Disks.store?_sound h

theorem store?_succeeds [GeneralView C] [GeneralExactView C ℚ] (b : RatDisk) (c : Rect C) :
    (∃ e, store? b c = some e) ↔ 0 ≤ b.radius ∧ IsFinite c.re ∧ IsFinite c.im :=
  Proofs.Numeric.Approx.Complex.Disks.store?_succeeds b c

theorem recover?_store? [GeneralView C] [GeneralExactView C ℚ]
    {c : Rect C} {e : Ball (Rect C) ℚ} (h : store? b c = some e) :
    ∃ d, recover? e = some d ∧ (read b).points dist ⊆ (read d).points dist :=
  Proofs.Numeric.Approx.Complex.Disks.recover?_store? h

theorem literal?_axes [OfScientific C] [Neg C] [GeneralView C] [GeneralExactView C ℚ]
    (l : Rect Literal) {r i : Ball C ℚ}
    (hr : l.re.ball? l.re.notationValue = some r) (hi : l.im.ball? l.im.notationValue = some i) :
    literal? C l = some ⟨⟨r.center, i.center⟩, r.radius + i.radius⟩ :=
  Proofs.Numeric.Approx.Complex.Disks.literal?_axes l hr hi

theorem literal?_sound [OfScientific C] [Neg C] [GeneralView C] [GeneralExactView C ℚ]
    {l : Rect Literal} {e : Ball (Rect C) ℚ} (h : literal? C l = some e) :
    e.center = l.map Literal.notationValue ∧ Rect.containsFinite e (l.map Literal.value) = true :=
  Proofs.Numeric.Approx.Complex.Disks.literal?_sound h

theorem add_mem (hx : x ∈ (read a).points dist) (hy : y ∈ (read b).points dist) :
    x + y ∈ (read (RatDisk.add a b)).points dist :=
  Proofs.Numeric.Approx.Complex.Disks.add_mem hx hy

theorem sub_mem (hx : x ∈ (read a).points dist) (hy : y ∈ (read b).points dist) :
    x - y ∈ (read (RatDisk.sub a b)).points dist :=
  Proofs.Numeric.Approx.Complex.Disks.sub_mem hx hy

theorem mul_mem (hx : x ∈ (read a).points dist) (hy : y ∈ (read b).points dist) :
    x * y ∈ (read (RatDisk.mul a b)).points dist :=
  Proofs.Numeric.Approx.Complex.Disks.mul_mem hx hy

theorem gap_bound (b : RatDisk) (hb : 0 ≤ b.radius) (h : (0 : ℂ) ∉ (read b).points dist) :
    0 < (gap b : ℝ) ∧ (gap b : ℝ) ≤ ‖b.center.toComplex‖ - b.radius :=
  Proofs.Numeric.Approx.Complex.Disks.gap_bound b hb h

theorem div?_succeeds (a b : RatDisk) :
    (∃ d, RatDisk.div? a b = some d) ↔
      0 ≤ a.radius ∧ 0 ≤ b.radius ∧ (0 : ℂ) ∉ (read b).points dist :=
  Proofs.Numeric.Approx.Complex.Disks.div?_succeeds a b

theorem div?_mem (h : RatDisk.div? a b = some d)
    (hx : x ∈ (read a).points dist) (hy : y ∈ (read b).points dist) :
    y ≠ 0 ∧ x / y ∈ (read d).points dist :=
  Proofs.Numeric.Approx.Complex.Disks.div?_mem h hx hy

theorem round?_sound {F : Ieee754.Std.Interchange} {m : Ieee754.RoundingMode}
    {e : Ball (Rect (Ieee754.Binary F)) ℚ} (h : round? F m b = some e) :
    ∃ p, e.center.toComplex? = some p ∧
      (read b).points dist ⊆ (Ball.mk p (e.radius : ℝ)).points dist := by
  obtain ⟨hc, p, hp, hs⟩ := store?_sound h
  exact ⟨p, hc ▸ hp, hs⟩

theorem round?_of_inRange {F : Ieee754.Std.Interchange} (hr : 0 ≤ b.radius)
    (hf : b.center.inRange F) : ∃ e, round? F .nearestTiesToEven b = some e := by
  obtain ⟨p, hp, _⟩ := Rect.round_error F b.center hf
  exact (store?_succeeds _ _).mpr ⟨hr, (Rect.finite_iff _).mp ⟨p, hp⟩⟩

end Silmaril.Numeric.Approx.RatDisk
