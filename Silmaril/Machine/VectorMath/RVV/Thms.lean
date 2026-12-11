module

public import Silmaril.Machine.VectorMath.RVV.Defs
import Silmaril.Proofs.Machine.VectorMath.RVV.Policy

public section
namespace Silmaril.Machine.VectorMath.Rvv

theorem tiling (s : Shape) :
    s.vlmax * (8 * s.sew.bits) = s.vlen * s.lmul.eighths :=
  Proofs.Machine.VectorMath.Rvv.tiling s

variable {s : Shape} (c : Control s)

/-- The executable choice mask describes all and only the permitted data results. -/
theorem write_range (old on out : Data s) :
    (∃ ones, write c ones old on = out) ↔ DataResult c old on out :=
  Proofs.Machine.VectorMath.Rvv.write_range c old on out

theorem data_zero {old on out : Data s} (h : DataResult c old on out) (hz : c.vl.val = 0) :
    out = old := by
  funext i
  simpa [Control.active, Control.inactive, hz] using h i

theorem data_full {old on out : Data s} (h : DataResult c old on out)
    (hv : c.vl.val = s.vlmax) (hm : ∀ i, c.enabled i = true) : out = on := by
  funext i
  simpa [Control.active, hv, hm i, i.isLt] using h i

theorem vadd_full (ones : Mask s) (old x y : Data s)
    (hv : c.vl.val = s.vlmax) (hm : ∀ i, c.enabled i = true) :
    vadd c ones old x y = fun i => x i + y i :=
  data_full c ((write_range c _ _ _).mp ⟨ones, rfl⟩) hv hm

theorem compare_zero {old on out : Mask s} (h : CompareResult c old on out)
    (hz : c.vl.val = 0) : out = old := by
  funext i
  simpa [Control.active, hz] using h i

theorem vmseq_permitted (old : Mask s) (x y : Data s) :
    CompareResult c old (fun i => x i == y i) (vmseq c old x y) := by
  intro i
  by_cases h : c.active i <;> simp [vmseq, h]

end Silmaril.Machine.VectorMath.Rvv
