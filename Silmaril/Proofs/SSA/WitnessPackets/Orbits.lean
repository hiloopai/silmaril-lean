module

public import Silmaril.SSA.WitnessPackets.Names.Defs
import Silmaril.SSA.TypedCompleteness.Complete.Thms

/-! Match fresh parts of key sets while fixing the environment, argument and owned heap. -/

public section

namespace SSA.WitnessPackets.Proofs

open Ref Nom SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y : sig.Ty}
  {P : Assn (model N) (A :: Y :: Γ)} {γ : (model N).env Γ} {x : (model N).ty A} {w : Heap N}

private theorem testing (h : Supplies P γ x w) : OrbitTest P γ x w := by
  intro T sub bound
  let B := supp (𝔸 := N) ((γ, x), w)
  let D := supp (γ, x) ∪ w.dom
  have d : D ⊆ B := by
    rw [show B = supp (γ, x) ∪ supp w from supp_prod _ _]
    exact Finset.union_subset_union (Finset.Subset.refl _) (Heap.dom_subset_supp w)
  have t : T ⊆ B := by
    rw [show B = supp (γ, x) ∪ supp w from supp_prod _ _]
    exact fun _ a => Finset.mem_union_right _ (Finset.mem_sdiff.mp (sub a)).1
  have td : Disjoint T D := Finset.disjoint_left.mpr fun _ a => (Finset.mem_sdiff.mp (sub a)).2
  obtain ⟨F, _, fc⟩ := Finset.exists_subset_card_eq (s := supp (𝔸 := N) x \ supp γ)
    (Nat.sub_le (missing γ x) T.card)
  obtain ⟨π, _, fresh⟩ := exists_fresh_perm F ∅ B (Finset.disjoint_empty_right _)
  let H := F.map π.toEmbedding
  have size : H.card = missing γ x - T.card := (Finset.card_map _).trans fc
  have k : (H ∪ T).card = missing γ x := by
    rw [Finset.card_union_of_disjoint (fresh.mono_right t), size, Nat.sub_add_cancel bound]
  obtain ⟨y, ky, hy⟩ := h (H ∪ T) k (Finset.disjoint_union_left.mpr ⟨fresh.mono_right d, td⟩)
  refine ⟨y, hy, Finset.subset_union_right.trans ky, size ▸ Finset.card_le_card ?_⟩
  exact fun _ a => Finset.mem_sdiff.mpr ⟨ky (Finset.mem_union_left _ a), Finset.disjoint_left.mp fresh a⟩

private theorem supplying (h : OrbitTest P γ x w) : Supplies P γ x w := by
  intro K size fresh
  let B := supp (𝔸 := N) ((γ, x), w)
  let T := K ∩ B
  let H := K \ B
  have sum : H.card + T.card = missing γ x := (Finset.card_sdiff_add_card_inter K B).trans size
  have sub : T ⊆ externalNames γ x w := by
    intro k hk
    obtain ⟨a, b⟩ := Finset.mem_inter.mp hk
    have ne := Finset.disjoint_left.mp fresh a
    rw [show B = supp (γ, x) ∪ supp w from supp_prod _ _] at b
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp b).resolve_left
      (fun v => ne (Finset.mem_union_left _ v)), ne⟩
  obtain ⟨y, py, tys, count⟩ := h T sub (by omega)
  have enough : H.card ≤ (supp (𝔸 := N) y \ B).card := by
    rw [show H.card = missing γ x - T.card by omega]
    exact count
  obtain ⟨F, fy, fc⟩ := Finset.exists_subset_card_eq enough
  have fd : Disjoint F B := Finset.disjoint_left.mpr fun _ a => (Finset.mem_sdiff.mp (fy a)).2
  have hd : Disjoint H B := Finset.disjoint_left.mpr fun _ a => (Finset.mem_sdiff.mp a).2
  have eq : Res.mk F ((γ, x), w) = Res.mk H ((γ, x), w) :=
    Res.mk_congr fun _ a => iff_of_false (Finset.disjoint_right.mp fd a) (Finset.disjoint_right.mp hd a)
  obtain ⟨π, fixed, moved, fix⟩ := TypedCompleteness.Complete.align fc eq fd hd
  have v := P.smul_mem π ((γ, y), x) w py
  change π • w ∈ P.sat ((π • γ, π • y), π • x) at v
  change ((π • γ, π • x), π • w) = ((γ, x), w) at fixed
  obtain ⟨ga, b⟩ := Prod.mk.inj fixed
  obtain ⟨g, a⟩ := Prod.mk.inj ga
  rw [g, a, b] at v
  refine ⟨π • y, ?_, v⟩
  rw [← map_supp]
  intro k hk
  by_cases kb : k ∈ B
  · exact Finset.mem_map.mpr ⟨k, tys (Finset.mem_inter.mpr ⟨hk, kb⟩), fix k kb⟩
  · have m : k ∈ H := Finset.mem_sdiff.mpr ⟨hk, kb⟩
    rw [← moved] at m
    obtain ⟨l, hl, e⟩ := Finset.mem_map.mp m
    exact Finset.mem_map.mpr ⟨l, (Finset.mem_sdiff.mp (fy hl)).1, e⟩

theorem supplies_iff_orbits : Supplies P γ x w ↔ OrbitTest P γ x w :=
  ⟨testing, supplying⟩

theorem supplies_iff_count (empty : externalNames γ x w = ∅) :
    Supplies P γ x w ↔ ∃ y, w ∈ P.sat ((γ, y), x) ∧
      missing γ x ≤ (supp (𝔸 := N) y \ supp ((γ, x), w)).card := by
  rw [supplies_iff_orbits, OrbitTest, empty]
  simp

end SSA.WitnessPackets.Proofs
