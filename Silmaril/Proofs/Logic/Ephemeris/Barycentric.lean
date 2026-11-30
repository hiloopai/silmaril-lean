module

public import Silmaril.Logic.Ephemeris.Barycentric.Defs

@[expose] public section
namespace Silmaril.Logic.Ephemeris.Proofs

open scoped BigOperators
variable {A B : Type}

theorem moment_shift (w : MassSupport A) (position : A → Vec3) (offset : Vec3) :
    w.moment (fun b => position b - offset) =
      fun i => w.moment position i - w.total * offset i := by
  funext i
  change (∑ b ∈ w.bodies, w.mass b * (position b i - offset i)) =
    (∑ b ∈ w.bodies, w.mass b * position b i) - (∑ b ∈ w.bodies, w.mass b) * offset i
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem barycentre_shift (w : MassSupport A) (position : A → Vec3) (offset : Vec3) :
    w.barycentre (fun b => position b - offset) = w.barycentre position - offset := by
  funext i
  change w.moment (fun b => position b - offset) i / w.total =
    w.moment position i / w.total - offset i
  rw [congrFun (moment_shift w position offset) i, sub_div,
    mul_div_cancel_left₀ _ (show w.total ≠ 0 from ne_of_gt w.total_pos)]

theorem moment_barycentric (w : MassSupport A) (position : A → Vec3) :
    w.moment (fun b => position b - w.barycentre position) = 0 := by
  rw [moment_shift]
  funext i
  change w.moment position i - w.total * (w.moment position i / w.total) = 0
  rw [mul_comm, div_mul_cancel₀ _ (show w.total ≠ 0 from ne_of_gt w.total_pos), sub_self]

theorem total_compatible {f : A ↪ B} {w : MassSupport A} {v : MassSupport B}
    (h : MassSupport.Compatible f w v) : w.total = v.total := by
  unfold MassSupport.total
  rw [← h.bodies_eq, Finset.sum_map]
  exact Finset.sum_congr rfl h.mass_eq

theorem moment_compatible {f : A ↪ B} {w : MassSupport A} {v : MassSupport B}
    (h : MassSupport.Compatible f w v) (position : B → Vec3) :
    w.moment (position ∘ f) = v.moment position := by
  funext i
  unfold MassSupport.moment
  rw [← h.bodies_eq, Finset.sum_map]
  exact Finset.sum_congr rfl fun b hb => congrArg (· * position (f b) i) (h.mass_eq b hb)

end Silmaril.Logic.Ephemeris.Proofs
