module

public import Silmaril.Numeric.Interval.Storage.Defs
public import Silmaril.Numeric.Interval.Arithmetic.Thms
public import Silmaril.Numeric.Approx.Ball.Binary.Thms

public section

namespace Silmaril.Proofs.Numeric.Interval.Storage

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Interval Silmaril.Numeric.Approx

variable {F G : Std.Interchange} {i : Interval F} {dst : Ball (Binary G) (Binary G)}

theorem storage_spec (h : i.toBinaryBall? G = some dst) :
    ∃ q b : Ball ℚ ℚ, i.toBall? = some q ∧ dst.toRat? = some b ∧
      q.radius + |q.center - b.center| ≤ b.radius ∧ enclose q ⊆ enclose dst := by
  unfold toBinaryBall? at h
  cases he : i.toBall? <;> simp [he] at h
  rename_i q
  obtain ⟨b, hb, hr⟩ := Ball.withBinaryRadius?_readback h
  exact ⟨q, b, rfl, hb, hr, Ball.enclose_subset_withBinaryRadius? h⟩

/-- Real balls can be certified without requiring an exact view of arbitrary real fields. -/
theorem realBall_subset {b : Ball ℝ ℝ} {x : ℝ}
    (hl : i.Contains (b.center - b.radius)) (hu : i.Contains (b.center + b.radius))
    (hx : x ∈ b.points dist) : i.Contains x := by
  rw [Ball.mem_points, Real.dist_eq, abs_le] at hx
  have h₁ : b.center - b.radius ≤ x := by linarith [hx.1]
  have h₂ : x ≤ b.center + b.radius := by linarith [hx.2]
  cases i with
  | invalid | empty => exact hl.elim
  | cc l u =>
    obtain ⟨a, _, ha, he, hlow⟩ := (Value.ordered_iff _ _ _).mp hl.1
    obtain ⟨_, d, he', hd, hhigh⟩ := (Value.ordered_iff _ _ _).mp hu.2
    cases he
    cases he'
    constructor
    · exact (Value.ordered_iff _ _ _).mpr ⟨a, x, ha, rfl, hlow.trans (EReal.coe_le_coe h₁)⟩
    · exact (Value.ordered_iff _ _ _).mpr ⟨x, d, rfl, hd, (EReal.coe_le_coe h₂).trans hhigh⟩

end Silmaril.Proofs.Numeric.Interval.Storage
