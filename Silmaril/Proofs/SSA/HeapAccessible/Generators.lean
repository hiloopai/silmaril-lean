module

public import Silmaril.SSA.HeapAccessible.Generators.Defs
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Presentable.Finite

public section

namespace Silmaril.SSA.HeapAccessible.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
variable {A H J : Type} [Nominal A H] [SmallCategory J] (F : J ⥤ Family A H)
variable [IsFiltered J] [DecidableEq A] [Infinite A] {i : J}

variable (s : Shape A H)

/-- A map from a tuple orbit into the colimit lifts once the support of its value has stabilized. -/
theorem probe_lifts (f : probe s ⟶ apex F) :
    ∃ (j : J) (g : probe s ⟶ F.obj j), f = g ≫ leg F j := by
  obtain ⟨i, x, hx⟩ := exists_put F (f (origin s))
  obtain ⟨j, u, hu⟩ := reaches_support F x
  let y := F.map u x
  have he : leg F j y = f (origin s) := (put_map F u x).trans hx
  have hfp : (F.obj j).fp y = s.heap := by
    rw [← (leg F j).map_fp y, he, Hom.map_fp f, origin_fp]
  have hs : supp (𝔸 := A) y ⊆ s.names := by
    rw [show supp (𝔸 := A) y = supp (f (origin s)) from hu.trans (congrArg supp hx)]
    exact (supp_map_subset f (Hom.map_smul f) _).trans (supp_subset (origin_support s))
  let g := fromProbe s y ((supp_supports y).mono hs) hfp
  exact ⟨j, g, probe_ext s (he.symm.trans (congrArg (leg F j) (fromProbe_origin s y _ _).symm))⟩

omit [DecidableEq A] [Infinite A] in
theorem probe_eq_lifts (i : J) (f g : probe s ⟶ F.obj i) (e : f ≫ leg F i = g ≫ leg F i) :
    ∃ (j : J) (u : i ⟶ j), f ≫ F.map u = g ≫ F.map u := by
  obtain ⟨j, u, hu⟩ := (put_eq F _ _).mp (HeapSlice.congr_apply e (origin s))
  exact ⟨j, u, probe_ext s hu⟩

theorem probe_presentable : IsFinitelyPresentable.{0} (probe s) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  refine ⟨fun _ _ _ => ⟨fun {D} => preservesColimit_of_preserves_colimit_cocone (sliceColimit D) ?_⟩⟩
  exact Types.FilteredColimit.isColimitOf' _ _ (probe_lifts D s) (probe_eq_lifts D s)

end Silmaril.SSA.HeapAccessible.Proofs
