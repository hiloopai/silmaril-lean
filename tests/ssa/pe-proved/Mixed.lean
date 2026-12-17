module

import Silmaril.SSA.KrishnaswamiPEProved.Thms

/-! Independent tests of Neel Krishnaswami's mixed table at 2d0080c6.
The inverse-image guard prevents a pool entry from being copied to a second key. -/

namespace SSA.V2d0080c6.SC.Pool.Examples

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise

noncomputable section

private def π := FinPerm.swap (1 : ℕ) 2
private def table : FMap ℕ Unit := FMap.single 1 ()

private theorem inverse : π⁻¹ 2 = 1 := by
  rw [π, FinPerm.swap_inv, FinPerm.swap_apply_right]

/-- A pool-side entry stays at 1. Its image at 2 is absent. -/
theorem kept :
    (mixMap {1} π table).val 1 = some () ∧ (mixMap {1} π table).val 2 = none := by
  simp [mixMap_val, inverse, table, FMap.val_single_self]

/-- The same entry on the observer's side appears at 2. -/
theorem transported : (mixMap ∅ π table).val 2 = some () := by
  simp [mixMap_val, FMap.smul_val, inverse, table, FMap.val_single_self]

/-- Renaming the whole table would give the wrong answer at the protected key's image. -/
theorem different : mixMap {1} π table ≠ mixMap ∅ π table := by
  intro h
  have e := congrArg (fun m : FMap ℕ Unit => m.val 2) h
  rw [kept.2, transported] at e
  cases e

end
end SSA.V2d0080c6.SC.Pool.Examples
