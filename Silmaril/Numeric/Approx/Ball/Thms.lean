module

public import Silmaril.Numeric.Approx.Ball.Defs
public import Silmaril.Numeric.Approx.Core.Thms
import Mathlib.Analysis.Normed.Group.Uniform
import Silmaril.Proofs.Numeric.Approx.Ball.Arithmetic
import Silmaril.Proofs.Numeric.Approx.Ball.Membership

/-! # Membership, transport and composition of closed error bounds -/

public section

namespace Silmaril.Numeric.Approx.Ball

variable {X Y : Type*} {d : X → X → ℝ} {e : Y → Y → ℝ}
variable {a b : Ball X ℝ} {x y : X}

@[simp] theorem mem_points : x ∈ a.points d ↔ d x a.center ≤ a.radius := Iff.rfl

theorem points_dist [PseudoMetricSpace X] (b : Ball X ℝ) :
    b.points dist = Metric.closedBall b.center b.radius := rfl

theorem mem_iff_norm [SeminormedAddCommGroup X] :
    x ∈ a.points dist ↔ ‖x - a.center‖ ≤ a.radius := by rw [mem_points, dist_eq_norm]

theorem center_mem [PseudoMetricSpace X] : a.center ∈ a.points dist ↔ 0 ≤ a.radius := by
  rw [mem_points, dist_self]

theorem radius_nonneg [PseudoMetricSpace X] (h : x ∈ a.points dist) : 0 ≤ a.radius :=
  dist_nonneg.trans h

theorem mem_zero [MetricSpace X] : x ∈ (Ball.mk y 0).points dist ↔ x = y := by
  simp [mem_points]

/-- Changing only the radius needs no distance laws. -/
theorem widen {r : ℝ} (h : a.radius ≤ r) :
    a.points d ⊆ (Ball.mk a.center r).points d :=
  fun _ hx => le_trans hx h

/-- Sufficient containment criterion using only the indicated triangle inequalities. -/
theorem subset (ht : ∀ z, d z b.center ≤ d z a.center + d a.center b.center)
    (hr : a.radius + d a.center b.center ≤ b.radius) : a.points d ⊆ b.points d :=
  fun z hz => (ht z).trans ((add_le_add hz le_rfl).trans hr)

theorem subset_dist [PseudoMetricSpace X] (h : a.radius + dist a.center b.center ≤ b.radius) :
    a.points dist ⊆ b.points dist :=
  Metric.closedBall_subset_closedBall' h

theorem subset_recenter [PseudoMetricSpace X] (a : Ball X ℝ) (c : X) :
    a.points dist ⊆ (a.recenter dist c).points dist :=
  subset_dist le_rfl

/-- Transport across spaces or norms. Only the bound relative to the given center
on the input ball is needed. -/
theorem mapsTo {f : X → Y} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z ∈ a.points d, e (f z) (f a.center) ≤ L * d z a.center) :
    Set.MapsTo f (a.points d) ((a.map f L).points e) :=
  fun z hz => (h z hz).trans (mul_le_mul_of_nonneg_left hz hL)

theorem add_mem [SeminormedAddCommGroup X] (hx : x ∈ a.points dist) (hy : y ∈ b.points dist) :
    x + y ∈ (a.add b).points dist :=
  dist_add_add_le_of_le hx hy

theorem mulRadius_nonneg {u v r s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ mulRadius u v r s :=
  add_nonneg (add_nonneg (mul_nonneg hu hs) (mul_nonneg hr hv)) (mul_nonneg hr hs)

/-- Any certified upper bounds on the center norms and radii may replace the exact ones. -/
theorem mulRadius_mono {u v r s U V R S : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hU : u ≤ U) (hV : v ≤ V) (hR : r ≤ R) (hS : s ≤ S) :
    mulRadius u v r s ≤ mulRadius U V R S :=
  add_le_add (add_le_add (mul_le_mul hU hS hs (hu.trans hU)) (mul_le_mul hR hV hv (hr.trans hR)))
    (mul_le_mul hR hS hs (hr.trans hR))

theorem mul_mem [NonUnitalSeminormedRing X] (hx : x ∈ a.points dist) (hy : y ∈ b.points dist) :
    x * y ∈ (a.mul b).points dist :=
  Proofs.Numeric.Approx.Ball.mul_mem hx hy

@[simp] theorem interpret_addRat (a b : Ball ℚ ℚ) :
    (a.addRat b).interpret toReal = (a.interpret toReal).add (b.interpret toReal) := by
  simp [interpret, addRat, add]

@[simp] theorem interpret_mulRat (a b : Ball ℚ ℚ) :
    (a.mulRat b).interpret toReal = (a.interpret toReal).mul (b.interpret toReal) := by
  simp [interpret, mulRat, mul, mulRadius, Real.norm_eq_abs]

variable {C R : Type*}

/-- A single check covers both center rounding and outward radius rounding. -/
theorem subset_interpret [PseudoMetricSpace X] [RealView R] {b' : Ball C R} {read : C → X}
    (h : a.radius + dist a.center (read b'.center) ≤ toReal b'.radius) :
    a.points dist ⊆ (b'.interpret read).points dist :=
  subset_dist h

/-- Enclosures forget the bits, including the sign of zero. -/
theorem enclose_finite [GeneralView C] [GeneralView R] (b' : Ball C R) {c r : ℝ}
    (hc : toValue b'.center = Value.finite c) (hr : toValue b'.radius = Value.finite r) :
    enclose b' = Value.finite '' (Ball.mk c r).points dist := by
  ext v
  simp [enclose, hc, hr]

theorem enclose_real [RealView C] [RealView R] (b' : Ball C R) :
    enclose b' = Value.finite '' (b'.interpret toReal).points dist :=
  enclose_finite b' rfl rfl

theorem finite_of_mem [GeneralView C] [GeneralView R] {b' : Ball C R} {v : Value}
    (h : v ∈ enclose b') : IsFinite b'.center ∧ IsFinite b'.radius ∧ IsFinite v := by
  obtain ⟨c, r, hc, hr, x, _, rfl⟩ := h
  exact ⟨⟨c, hc⟩, ⟨r, hr⟩, x, toValue_value _⟩

theorem mem_enclose_real [RealView C] [RealView R] {b' : Ball C R} {z : ℝ} :
    Value.finite z ∈ enclose b' ↔ |z - toReal b'.center| ≤ toReal b'.radius := by
  rw [enclose_real]
  simp [mem_points, Real.dist_eq, interpret]

/-- Scalar enclosure membership can be composed using the ambient space laws. -/
theorem finite_mem_enclose [RealView C] [RealView R] {b' : Ball C R} {z : ℝ} :
    Value.finite z ∈ enclose b' ↔ z ∈ (b'.interpret toReal).points dist := by
  rw [enclose_real]
  simp

theorem addRat_mem {p q : Ball ℚ ℚ} {u v : ℝ}
    (hu : Value.finite u ∈ enclose p) (hv : Value.finite v ∈ enclose q) :
    Value.finite (u + v) ∈ enclose (p.addRat q) := by
  rw [finite_mem_enclose, interpret_addRat]
  exact add_mem (finite_mem_enclose.mp hu) (finite_mem_enclose.mp hv)

theorem mulRat_mem {p q : Ball ℚ ℚ} {u v : ℝ}
    (hu : Value.finite u ∈ enclose p) (hv : Value.finite v ∈ enclose q) :
    Value.finite (u * v) ∈ enclose (p.mulRat q) := by
  rw [finite_mem_enclose, interpret_mulRat]
  exact mul_mem (finite_mem_enclose.mp hu) (finite_mem_enclose.mp hv)

theorem contains_iff [GeneralView C] [GeneralExactView C ℚ] [GeneralView R] [GeneralExactView R ℚ]
    [GeneralView X] [GeneralExactView X ℚ] (b' : Ball C R) (z : X) :
    b'.contains z = true ↔ toValue z ∈ enclose b' :=
  Proofs.Numeric.Approx.Ball.contains_iff b' z

theorem ratRadius?_eq_some_iff [GeneralView R] [GeneralExactView R ℚ] (r : R) (q : ℚ) :
    ratRadius? r = some q ↔ toValue r = Value.finite q ∧ 0 ≤ q :=
  Proofs.Numeric.Approx.Ball.ratRadius?_eq_some_iff r q

theorem toRat?_eq_some_iff [GeneralView C] [GeneralExactView C ℚ]
    [GeneralView R] [GeneralExactView R ℚ] (b' : Ball C R) (q : Ball ℚ ℚ) :
    b'.toRat? = some q ↔ toValue b'.center = Value.finite q.center ∧
      toValue b'.radius = Value.finite q.radius ∧ 0 ≤ q.radius :=
  Proofs.Numeric.Approx.Ball.toRat?_eq_some_iff b' q

theorem enclose_toRat? [GeneralView C] [GeneralExactView C ℚ]
    [GeneralView R] [GeneralExactView R ℚ] {b' : Ball C R} {q : Ball ℚ ℚ}
    (h : b'.toRat? = some q) : enclose b' = enclose q := by
  obtain ⟨hc, hr, _⟩ := (toRat?_eq_some_iff _ _).mp h
  rw [enclose_finite b' hc hr, enclose_real]
  rfl

theorem enclose_zero [RealView C] (c : C) :
    enclose (Ball.mk c (0 : ℝ)) = {toValue c} := by
  rw [enclose_real, points_dist]
  simp [interpret, toValue_of_real]

/-- Store a real ball in general scalar carriers without losing any of its observations.
An upper bound alone would not rule out an infinite radius. -/
theorem enclose_subset {A B : Type*} [RealView A] [RealView B] [GeneralView C] [GeneralView R]
    (src : Ball A B) (dst : Ball C R)
    {c r : ℝ} (hc : toValue dst.center = Value.finite c) (hr : toValue dst.radius = Value.finite r)
    (h : toReal src.radius + dist (toReal src.center) c ≤ r) : enclose src ⊆ enclose dst := by
  rw [enclose_real, enclose_finite dst hc hr]
  exact Set.image_mono (subset_dist h)

end Silmaril.Numeric.Approx.Ball

namespace Silmaril.Numeric.Approx.CertifiedBall

variable {X C R D S : Type*} [RealView R] [RealView S]
variable {d : X → X → ℝ} {read : C → X} {other : D → X}

theorem center_mem (a : CertifiedBall d read R) : a.center ∈ a.bound.points d := a.within

theorem approxCenter_mem [PseudoMetricSpace X] (a : CertifiedBall dist read R) :
    read a.approxCenter ∈ (a.toPreBall.toBall.interpret id).points dist :=
  (dist_comm _ _).le.trans a.within

theorem center_mem_enclose [RealView C] (a : CertifiedBall dist (toReal (α := C)) R) :
    Value.finite a.center ∈ enclose a.toPreBall.stored := by
  rw [Ball.enclose_real]
  exact ⟨a.center, a.center_mem, rfl⟩

/-- Convert a membership proof to a well-formed pre-ball, preserving the stored fields. -/
@[expose] def ofMem [PseudoMetricSpace X] (b : Ball C R) (x : X)
    (h : x ∈ (b.interpret read).points dist) : CertifiedBall dist read R where
  center := x
  approxCenter := b.center
  radius := b.radius
  nonneg := Ball.radius_nonneg h
  within := h

/-- Transport both centers through the same map, possibly changing the distance. -/
@[expose] def map {Y : Type*} {e : Y → Y → ℝ} (a : CertifiedBall d read R) (f : X → Y) (L : ℝ)
    (hL : 0 ≤ L) (h : ∀ z ∈ a.bound.points d, e (f z) (f a.bound.center) ≤ L * d z a.bound.center) :
    CertifiedBall e (id : Y → Y) ℝ where
  center := f a.center
  approxCenter := f a.bound.center
  radius := L * toReal a.radius
  nonneg := mul_nonneg hL a.nonneg
  within := Ball.mapsTo hL h a.center_mem

/-- Change either representation, with an explicit budget for the displacement. -/
@[expose] def store [PseudoMetricSpace X] (a : CertifiedBall dist read R) (b : Ball D S)
    (h : toReal a.radius + dist (read a.approxCenter) (other b.center) ≤ toReal b.radius) :
    CertifiedBall dist other S :=
  ofMem b a.center (Ball.subset_interpret (a := a.bound) h a.center_mem)

@[expose] def add [SeminormedAddCommGroup X]
    (a : CertifiedBall dist read R) (b : CertifiedBall dist other S) :
    CertifiedBall dist (id : X → X) ℝ :=
  ofMem (a.bound.add b.bound) (a.center + b.center) (Ball.add_mem a.center_mem b.center_mem)

@[expose] def mul [NonUnitalSeminormedRing X]
    (a : CertifiedBall dist read R) (b : CertifiedBall dist other S) :
    CertifiedBall dist (id : X → X) ℝ :=
  ofMem (a.bound.mul b.bound) (a.center * b.center) (Ball.mul_mem a.center_mem b.center_mem)

end Silmaril.Numeric.Approx.CertifiedBall
