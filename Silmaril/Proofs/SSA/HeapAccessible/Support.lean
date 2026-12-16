module

public import Silmaril.SSA.HeapAccessible.Colimit.Thms

public section

namespace Silmaril.SSA.HeapAccessible.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
variable {A H J : Type} [Nominal A H] [SmallCategory J] (F : J ⥤ Family A H)
variable [IsFiltered J] [DecidableEq A] [Infinite A] {i : J}

private theorem omit_name (x : F.obj i) (a : A) (ha : a ∉ supp (put F i x)) :
    ∃ (j : J) (f : i ⟶ j), a ∉ supp (F.map f x) := by
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) x)
  have hb' : b ∉ supp (put F i x) :=
    fun h => hb (supp_map_subset (leg F i) (leg F i).map_smul x h)
  let π := FinPerm.swap a b
  have h : put F i (π • x) = put F i x := by
    apply smul_eq_of_fixes_supp (π := π) (x := put F i x)
    intro c hc
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hc)) (fun e => hb' (e ▸ hc))
  obtain ⟨j, f, e⟩ := (put_eq F _ _).mp h
  refine ⟨j, f, fun hmem => ?_⟩
  have fixed : π • F.map f x = F.map f x := (Hom.map_smul (F.map f) π x).symm.trans e
  rw [← fixed, mem_supp_smul, show π⁻¹ a = b by simp [π]] at hmem
  exact hb (supp_map_subset (F.map f) (Hom.map_smul (F.map f)) x hmem)

private theorem omit_names (s : Finset A) (x : F.obj i) (hs : Disjoint s (supp (put F i x))) :
    ∃ (j : J) (f : i ⟶ j), Disjoint s (supp (F.map f x)) := by
  induction s using Finset.induction_on generalizing i with
  | empty => exact ⟨i, 𝟙 _, Finset.disjoint_empty_left _⟩
  | @insert a s _ ih =>
    rw [Finset.disjoint_insert_left] at hs
    obtain ⟨j, f, h⟩ := ih x hs.2
    obtain ⟨k, g, hg⟩ := omit_name F (F.map f x) a (by rw [put_map]; exact hs.1)
    refine ⟨k, f ≫ g, ?_⟩
    rw [F.map_comp, HeapSlice.comp_apply, Finset.disjoint_insert_left]
    exact ⟨hg, h.mono_right (supp_map_subset (F.map g) (Hom.map_smul (F.map g)) _)⟩

/-- An element reaches its colimit's least support at some stage. -/
theorem reaches_support (x : F.obj i) :
    ∃ (j : J) (f : i ⟶ j), supp (𝔸 := A) (F.map f x) = supp (put F i x) := by
  let s := supp (𝔸 := A) x \ supp (put F i x)
  obtain ⟨j, f, hf⟩ := omit_names F s x Finset.sdiff_disjoint
  refine ⟨j, f, Finset.Subset.antisymm ?_ ?_⟩
  · intro a ha
    by_contra hn
    exact Finset.disjoint_left.mp hf
      (Finset.mem_sdiff.mpr ⟨supp_map_subset (F.map f) (Hom.map_smul (F.map f)) x ha, hn⟩) ha
  · rw [← put_map F f x]
    exact supp_map_subset (leg F j) (leg F j).map_smul _

/-- Equality modulo restriction is witnessed at a single stage. -/
theorem restriction_lifts (B C : Finset A) (x y : F.obj i)
    (h : Res.mk B (put F i x) = Res.mk C (put F i y)) :
    ∃ (k : J) (f : i ⟶ k), Res.mk B (F.map f x) = Res.mk C (F.map f y) := by
  obtain ⟨π, he, hn⟩ := Res.mk_eq_mk.mp h
  obtain ⟨j, f, hf⟩ := reaches_support F x
  have e : put F j (π • F.map f x) = put F j (F.map f y) := by
    change π • put F j (F.map f x) = _
    rw [put_map, put_map]
    exact he
  obtain ⟨k, g, hg⟩ := (put_eq F _ _).mp e
  refine ⟨k, f ≫ g, ?_⟩
  rw [F.map_comp, HeapSlice.comp_apply, HeapSlice.comp_apply, Res.mk_eq_mk]
  refine ⟨π, (Hom.map_smul (F.map g) π _).symm.trans hg, fun a ha => hn a ?_⟩
  rw [← hf]
  exact supp_map_subset (F.map g) (Hom.map_smul (F.map g)) _ ha

end Silmaril.SSA.HeapAccessible.Proofs
