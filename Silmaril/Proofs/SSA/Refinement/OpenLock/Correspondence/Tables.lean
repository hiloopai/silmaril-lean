module

public import Silmaril.SSA.Refinement.OpenLock.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms

/-! Identify the singleton and pair witnesses with the e62cbca4 tables and cells. -/

public section

namespace SSA.Refinement.OpenLock.Correspondence.Proofs

universe u

open Nom SepAlg Pool Observations
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R : F} {p g g' : Part A W F}

omit [Infinite A] [Nominal A F] in
theorem shares_one (H : Finset A) :
    shares W {ℓ} H R = cell W ℓ (halfCell (decide (ℓ ∈ H)) R) := by
  unfold shares cell
  congr 3
  apply FMap.ext_val
  funext k
  by_cases h : k = ℓ <;> simp [onKeys, h, half, halfCell]

theorem table_one :
    table W {ℓ} {ℓ} R = heldTbl ℓ R := by
  unfold table heldTbl
  congr 1
  apply FMap.ext_val
  funext k
  by_cases h : k = ℓ <;> simp [onKeys, h]

omit [Infinite A] [Nominal A F] in
theorem shares_two (H : Finset A) :
    shares W {ℓ, m} H R =
      cell2 W ℓ (halfCell (decide (ℓ ∈ H)) R) m (halfCell (decide (m ∈ H)) R) := by
  unfold shares cell2
  congr 3
  apply FMap.ext_val
  funext k
  by_cases l : k = ℓ
  · simp [onKeys, l, half, halfCell]
  · by_cases h : k = m
    · subst k
      simp [onKeys, l, half, halfCell]
    · simp [onKeys, l, h]

theorem table_two (ne : ℓ ≠ m) :
    table W {ℓ, m} {m} R = tbl2 ℓ R m R := by
  unfold table tbl2
  congr 1
  apply FMap.ext_val
  funext k
  by_cases l : k = ℓ
  · simp [onKeys, l, ne]
  · by_cases h : k = m <;> simp [onKeys, l, h, ne.symm]

end SSA.Refinement.OpenLock.Correspondence.Proofs
