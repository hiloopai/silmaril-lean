module

public import Silmaril.SSA.Refinement.OpenLock.Defs

/-! The same table action validates either participant's first acquisition. -/

public section

namespace SSA.Refinement.OpenLock.Proofs

universe u
open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {K H D : Finset A} {R : F} {ℓ m t : A} {sem : F → Set (Part A W F)}

theorem split_cell (hit : ℓ ∈ K) :
    Join (shares W (K.erase ℓ) H R) (cell W ℓ (half (decide (ℓ ∈ H)) R)) (shares W K H R) := by
  refine part_join_iff.mpr ⟨join_emp _, join_emp _, FMap.join_iff.mpr ?_, join_emp _⟩
  intro k
  by_cases eq : k = ℓ
  · subst k
    simp [shares, cell, onKeys, hit, OJoin]
  · by_cases hk : k ∈ K <;> simp [shares, cell, onKeys, eq, hk, OJoin]

theorem split_free (hit : ℓ ∈ K) (free : ℓ ∉ H) :
    Join (shares W (K.erase ℓ) H R) (cell W ℓ (half false R)) (shares W K H R) := by
  simpa [free] using (split_cell (W := W) (H := H) (R := R) hit)

theorem split_held (hit : ℓ ∈ K) :
    Join (shares W (K.erase ℓ) H R) (cell W ℓ (half true R)) (shares W K (insert ℓ H) R) := by
  refine part_join_iff.mpr ⟨join_emp _, join_emp _, FMap.join_iff.mpr ?_, join_emp _⟩
  intro k
  by_cases eq : k = ℓ
  · subst k
    simp [shares, cell, onKeys, hit, OJoin]
  · by_cases hk : k ∈ K <;> simp [shares, cell, onKeys, eq, hk, OJoin]

theorem table_insert (hit : ℓ ∈ K) :
    (table W K H R).lkIns ℓ (R, .held) = table W K (insert ℓ H) R := by
  unfold table Tbl.lkIns
  congr 1
  apply FMap.ext_val
  funext k
  by_cases eq : k = ℓ <;> simp [onKeys, eq, hit]

theorem acquire {L : Finset A} (hit : ℓ ∈ K) (free : ℓ ∉ H) (no : ℓ ∉ L) :
    TAct sem (table W K H R) (shares W K L R) (.acquire ℓ emp)
      (table W K (insert ℓ H) R) (shares W K (insert ℓ L) R) := by
  rw [← table_insert hit]
  refine .acquire ℓ (half false R) emp rfl (split_free hit no) ?_ (split_held hit) (join_emp _)
  simp [table, onKeys, hit, free, half]

end SSA.Refinement.OpenLock.Proofs
