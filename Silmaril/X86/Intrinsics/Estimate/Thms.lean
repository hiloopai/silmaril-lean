module

public import Silmaril.X86.Intrinsics.Estimate.Accuracy
public import Silmaril.X86.Intrinsics.FP.Thms
import Silmaril.Proofs.X86.Intrinsics.Estimate.Basic

public section

namespace Silmaril.X86.Intrinsics.Estimate

open Numeric.Ieee754 Numeric.Approx

theorem tolerance_bounds (op : Op) (F : Std.Interchange) :
    0 ≤ (op.tolerance F : ℝ) ∧ (op.tolerance F : ℝ) < 1 :=
  Proofs.X86.Intrinsics.Estimate.tolerance_bounds op F

theorem target_mem (op : Op) (F : Std.Interchange) (t z : ℝ)
    (h : relative op F t z) : t ∈ (enclosure op F z).points dist :=
  Proofs.X86.Intrinsics.Estimate.target_mem op F t z h

variable {F : Std.Interchange} {bits : Nat} (p : FP bits F) (op : Op)
  (candidate : Binary F → Binary F) (upper x old : BitVec bits)
  (form : Form bits) (m : Mask) (sae : Bool) (i : p.Index)

theorem forced_independent (other : Binary F → Binary F) (v : Binary F)
    (r : Result (Binary F)) (h : forced op v = some r) :
    eval op candidate v = eval op other v := by simp [eval, h]

theorem read_active (h : form.copies i.val = false) (a : m.active i.val = true) :
    p.read (run p op candidate upper x old form m sae).value i =
      (eval op candidate (p.read x i)).value := by
  unfold run
  rw [p.read_run, p.lane_active _ _ _ _ _ _ _ h a]
  cases sae <;> rfl

/-- Only this evaluated slot needs an accuracy certificate. -/
theorem active_enclosure (h : form.copies i.val = false) (a : m.active i.val = true)
    (cert : admissible op (p.read x i) (eval op candidate (p.read x i)).value) :
    ∃ v z : ℝ, toValue (p.read x i) = Value.finite v ∧
      toValue (p.read (run p op candidate upper x old form m sae).value i) = Value.finite z ∧
      target op v ∈ (enclosure op F z).points dist := by
  rw [read_active p op candidate upper x old form m sae i h a]
  obtain ⟨v, z, hv, hz, bound⟩ := cert
  exact ⟨v, z, hv, hz, target_mem op F _ _ bound⟩

end Silmaril.X86.Intrinsics.Estimate
