module

public import Silmaril.SSA.LocalDivergence.Relay.Paint.Defs

/-!
# Credential changes and the separation algebra

The lock cells and finite maps are from Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Paint
open Nom Pool SepAlg
open scoped ProdAlg

variable {V : Type} (f : ℤ → V → V) (m : FMap ℤ V) (a : ℤ) (v : V)

theorem map_insert : mapEntries f (m.insert a v) = (mapEntries f m).insert a (f a v) := by
  apply FMap.ext_val
  funext b
  by_cases h : b = a <;> simp [mapEntries, h]

theorem map_erase : mapEntries f (m.erase a) = (mapEntries f m).erase a := by
  apply FMap.ext_val
  funext b
  by_cases h : b = a <;> simp [mapEntries, h]

private theorem map_single : mapEntries f (FMap.single a v) = FMap.single a (f a v) := by
  apply FMap.ext_val
  funext b
  by_cases h : b = a <;> simp [mapEntries, h]

variable (y : ℤ) (c : Credit)

theorem paint_cell (a : ℤ) (d : LCell Formula) :
    paint y c (cell World a d) = cell World a (paintCell y c a d) := by
  simp only [paint, cell, map_single]

theorem paint_eq_of_none {p : PartR} (h : p.2.2.1.val y = none) : paint y c p = p := by
  have he : mapEntries (paintCell y c) p.2.2.1 = p.2.2.1 := by
    apply FMap.ext_val
    funext a
    by_cases ha : a = y
    · simp [mapEntries, ha, h]
    · change (p.2.2.1.val a).map (paintCell y c a) = _
      cases p.2.2.1.val a <;> simp [paintCell, paintFormula, ha]
  simp only [paint, he]

theorem paint_join {p q z : PartR} (h : Join p q z) :
    Join (paint y c p) (paint y c q) (paint y c z) := by
  refine ⟨h.1, h.2.1, FMap.join_iff.2 ?_, h.2.2.2⟩
  intro a
  apply OJoin.map (f := paintCell y c a) _ (FMap.join_iff.1 h.2.2.1 a)
  intro d e b hj
  exact ⟨congrArg (paintFormula y c a) hj.1, congrArg (paintFormula y c a) hj.2.1, hj.2.2⟩

private theorem supp_cells (n : ℕ) (m : FMap ℤ (LCell Formula)) :
    supp (𝔸 := ℤ) (mapEntries (paintCell y (.inl n)) m) ⊆ supp m := by
  intro a ha
  rcases FMap.mem_supp.1 ha with ha | ⟨b, d, hd, hs⟩
  · exact m.dom_subset_supp ha
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hd
  by_cases h : b = y
  · simp [LCell.supp_eq, paintCell, paintFormula, h] at hs
  · exact FMap.supp_val_subset he (by simpa [paintCell, paintFormula, h] using hs)

theorem supp_paint (n : ℕ) (p : PartR) : supp (𝔸 := ℤ) (paint y (.inl n) p) ⊆ supp p := by
  rcases p with ⟨w, h, m, r⟩
  simp only [paint, supp_prod]
  exact Finset.union_subset_union_right (Finset.union_subset_union_right
    (Finset.union_subset_union_left (supp_cells y n m)))

end SSA.LocalDivergence.Relay.Proofs.Paint
