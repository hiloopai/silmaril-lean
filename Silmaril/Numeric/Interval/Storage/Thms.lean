module

public import Silmaril.Numeric.Interval.Storage.Defs
public import Silmaril.Numeric.Interval.Arithmetic.Thms
public import Silmaril.Numeric.Approx.Ball.Binary.Thms
import Silmaril.Proofs.Numeric.Interval.Storage

/-! # Containment and conditional exactness for interval and ball conversions -/

public section

namespace Silmaril.Numeric.Interval

open Ieee754 Approx

variable {F G : Std.Interchange} {i : Interval F} {dst : Ball (Binary G) (Binary G)} {x : ℝ}

/-- Real balls can be certified without exact rational views of their fields. -/
theorem realBall_subset {b : Ball ℝ ℝ}
    (hl : i.Contains (b.center - b.radius)) (hu : i.Contains (b.center + b.radius))
    (hx : x ∈ b.points dist) : i.Contains x :=
  Proofs.Numeric.Interval.Storage.realBall_subset hl hu hx

/-- Successful storage has finite readback and pays for center displacement. -/
theorem storage_spec (h : i.toBinaryBall? G = some dst) :
    ∃ q b : Ball ℚ ℚ, i.toBall? = some q ∧ dst.toRat? = some b ∧
      q.radius + |q.center - b.center| ≤ b.radius ∧ enclose q ⊆ enclose dst :=
  Proofs.Numeric.Interval.Storage.storage_spec h

theorem toBinaryBall_mem (h : i.toBinaryBall? G = some dst) (hx : i.Contains x) :
    Value.finite x ∈ enclose dst := by
  obtain ⟨_, _, hq, _, _, hs⟩ := storage_spec h
  exact hs (Ball.finite_mem_enclose.mpr ((toBall_mem hq).mp hx))

/-- Reading back the exact midpoint and radius suffices for equality. -/
theorem exactBall_mem {q : Ball ℚ ℚ} (hq : i.toBall? = some q) (hd : dst.toRat? = some q) :
    i.Contains x ↔ Value.finite x ∈ enclose dst := by
  rw [Ball.enclose_toRat? hd, Ball.finite_mem_enclose, toBall_mem hq]

theorem ball_roundtrip_mem (H : Std.Interchange) (h : i.toBinaryBall? G = some dst)
    (hx : i.Contains x) : (ofBall H dst).Contains x := by
  obtain ⟨_, _, _, hd, _⟩ := storage_spec h
  exact ofBall_mem H hd (toBinaryBall_mem h hx)

theorem store_sum_mem {j : Interval F} {y : ℝ} (h : (i.add j).toBinaryBall? G = some dst)
    (hx : i.Contains x) (hy : j.Contains y) : Value.finite (x + y) ∈ enclose dst :=
  toBinaryBall_mem h (add_mem hx hy)

end Silmaril.Numeric.Interval
