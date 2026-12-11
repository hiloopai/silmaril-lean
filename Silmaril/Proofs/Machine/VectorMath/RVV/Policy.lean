module

public import Silmaril.Machine.VectorMath.RVV.Defs

public section
namespace Silmaril.Proofs.Machine.VectorMath.Rvv
open Silmaril.Machine.VectorMath Silmaril.Machine.VectorMath.Rvv

theorem tiling (s : Shape) :
    s.vlmax * (8 * s.sew.bits) = s.vlen * s.lmul.eighths := by
  rcases s with ⟨k, w, m, h⟩
  have bound : w.bits ≤ 8 * m.eighths := h
  cases w <;> cases m <;>
    simp only [Shape.vlmax, Shape.vlen, Lmul.eighths, Element.bits] at bound ⊢ <;> omega

theorem write_range {s : Shape} (c : Control s) (old on out : Data s) :
    (∃ ones, write c ones old on = out) ↔ DataResult c old on out := by
  constructor
  · rintro ⟨ones, rfl⟩ i
    unfold write
    split
    · rfl
    · split
      · rename_i h
        exact Or.inr ⟨h.1, rfl⟩
      · exact Or.inl rfl
  · intro h
    refine ⟨fun i => out i != old i, funext fun i => ?_⟩
    specialize h i
    by_cases a : c.active i
    · simpa [write, a] using (ite_eq_left a ▸ h).symm
    · rw [ite_eq_right a] at h
      by_cases same : out i = old i
      · simp [write, a, same]
      · obtain ⟨pol, val⟩ := h.resolve_left same
        simp [write, a, pol, same, ← val]

end Silmaril.Proofs.Machine.VectorMath.Rvv
