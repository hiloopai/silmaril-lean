module

public import Silmaril.Prelude.CReflect.Projection

public section
namespace Silmaril.Proofs.Prelude.CReflect
open Silmaril.CReflect
variable {ι : Type}

theorem fits_inside (x y : Projection ι) (l : Layout)
    (hx : x.Fits y.node.layout) (hy : y.Fits l) : (x.inside y).Fits l := by
  obtain ⟨bx, dx, ax⟩ := hx
  obtain ⟨by', dy, ay⟩ := hy
  refine ⟨?_, ?_⟩
  · change y.offset + x.offset + x.node.layout.size ≤ l.size
    omega
  · cases pack : y.packed
    · have e : y.effective = y.node.layout := by simp [Projection.effective, CLayout.effective, pack]
      rw [e] at dy ay
      simpa [Projection.inside, Projection.effective, pack] using
        And.intro (Nat.dvd_add (Nat.dvd_trans ax dy) dx) (Nat.dvd_trans ax ay)
    · simp [Projection.inside, Projection.effective, CLayout.effective,
        OffsetSet.Placement.Field.packed, pack]

end Silmaril.Proofs.Prelude.CReflect
