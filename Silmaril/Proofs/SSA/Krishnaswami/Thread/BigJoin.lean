module

public import Silmaril.SSA.Krishnaswami.Thread.BigJoin.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/BigJoin.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

section Alg

variable {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι]

namespace BigJoin

variable {f f' : ι → L} {s t : Finset ι} {i : ι} {r x y z : L}

theorem proof_congr (h : ∀ i ∈ s, f i = f' i) (hx : BigJoin f s x) : BigJoin f' s x := by
  induction hx with
  | empty => exact empty
  | @insert i s r x hi _ hj ih =>
    refine insert hi (ih fun j hjs => h j (Finset.mem_insert_of_mem hjs)) ?_
    rw [← h i (Finset.mem_insert_self i s)]
    exact hj

theorem proof_empty_iff : BigJoin f ∅ x ↔ x = emp := by
  refine ⟨fun h => ?_, fun h => h ▸ empty⟩
  generalize hs : (∅ : Finset ι) = s at h
  cases h with
  | empty => rfl
  | insert _ _ _ => exact absurd hs.symm (Finset.insert_ne_empty _ _)

theorem proof_take (hx : BigJoin f s x) (hi : i ∈ s) :
    ∃ r, BigJoin f (s.erase i) r ∧ Join (f i) r x := by
  induction hx with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | @insert j s r x hj hr hjx ih =>
    by_cases hij : i = j
    · subst hij
      rw [Finset.erase_insert hj]
      exact ⟨r, hr, hjx⟩
    · obtain ⟨r', hr', hir⟩ := ih (Finset.mem_of_mem_insert_of_ne hi hij)
      obtain ⟨u, hu, hiu⟩ := join_assoc hir (join_comm hjx)
      rw [Finset.erase_insert_of_ne (Ne.symm hij)]
      exact ⟨u, insert (fun h => hj (Finset.mem_of_mem_erase h)) hr' (join_comm hu), hiu⟩

theorem proof_func (hx : BigJoin f s x) (hy : BigJoin f s y) : x = y := by
  induction hx generalizing y with
  | empty => exact (proof_empty_iff.1 hy).symm
  | @insert i s r x hi _ hj ih =>
    obtain ⟨r', hr', hj'⟩ := hy.proof_take (Finset.mem_insert_self i s)
    rw [Finset.erase_insert hi] at hr'
    obtain rfl := ih hr'
    exact join_func hj hj'

theorem proof_put (hi : i ∉ s) (hr : BigJoin f s r) (hj : Join y r x) :
    BigJoin (Function.update f i y) (Insert.insert i s) x := by
  refine insert hi (hr.proof_congr fun j hjs => ?_) ?_
  · have hji : j ≠ i := fun h => hi (h ▸ hjs)
    rw [Function.update_of_ne hji]
  · rw [Function.update_self]
    exact hj

theorem proof_union (hd : Disjoint s t) (hx : BigJoin f s x) (hy : BigJoin f t y) (hz : Join x y z) :
    BigJoin f (s ∪ t) z := by
  induction hx generalizing z with
  | empty =>
    obtain rfl := join_func hz (join_comm (join_emp y))
    rwa [Finset.empty_union]
  | @insert i s r x hi _ hj ih =>
    rw [Finset.disjoint_insert_left] at hd
    obtain ⟨u, hu, hiu⟩ := join_assoc hj hz
    rw [Finset.insert_union]
    exact insert (fun h => (Finset.mem_union.1 h).elim hi hd.1) (ih hd.2 hu) hiu

theorem proof_split (hd : Disjoint s t) (hz : BigJoin f (s ∪ t) z) :
    ∃ x y, BigJoin f s x ∧ BigJoin f t y ∧ Join x y z := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    rw [Finset.empty_union] at hz
    exact ⟨emp, z, empty, hz, join_comm (join_emp z)⟩
  | insert i s hi ih =>
    rw [Finset.disjoint_insert_left] at hd
    obtain ⟨r, hr, hir⟩ := hz.proof_take (Finset.mem_union_left t (Finset.mem_insert_self i s))
    rw [Finset.insert_union, Finset.erase_insert
      (fun h => (Finset.mem_union.1 h).elim hi hd.1)] at hr
    obtain ⟨x, y, hx, hy, hxy⟩ := ih hd.2 hr
    obtain ⟨u, hu, hyu⟩ := join_assoc (join_comm hxy) (join_comm hir)
    exact ⟨u, y, insert hi hx (join_comm hu), hy, join_comm hyu⟩

theorem proof_image {κ : Type*} [DecidableEq κ] (e : ι → κ) (he : Set.InjOn e ↑s) (g : κ → L)
    (h : ∀ i ∈ s, g (e i) = f i) (hx : BigJoin f s x) : BigJoin g (s.image e) x := by
  induction hx with
  | empty => rw [Finset.image_empty]; exact empty
  | @insert i s r x hi _ hj ih =>
    rw [Finset.coe_insert] at he
    rw [Finset.image_insert]
    refine insert (fun hm => ?_)
      (ih (he.mono (Set.subset_insert _ _)) fun j hjs => h j (Finset.mem_insert_of_mem hjs)) ?_
    · obtain ⟨j, hjs, hji⟩ := Finset.mem_image.1 hm
      obtain rfl := he (Set.mem_insert_of_mem _ (Finset.mem_coe.2 hjs)) (Set.mem_insert _ _) hji
      exact hi hjs
    · rw [h i (Finset.mem_insert_self i s)]
      exact hj

end BigJoin

end Alg

section Names

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {L : Type*} [NomSepAlg 𝔸 L]

theorem proof_supp_emp : supp (𝔸 := 𝔸) (emp : L) = ∅ :=
  Finset.subset_empty.1 (Nom.supp_subset fun π _ => NomSepAlg.smul_emp π)

namespace BigJoin

variable {ι : Type*} [DecidableEq ι] {f : ι → L} {s : Finset ι} {i : ι} {x : L} {D : Finset 𝔸}

theorem proof_supp_le (hW1 : NomSepAlg.W1 𝔸 L) (hx : BigJoin f s x) (hi : i ∈ s) :
    supp (𝔸 := 𝔸) (f i) ⊆ supp x := by
  induction hx with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | @insert j s r x _ _ hj ih =>
    rw [hW1 _ _ _ hj]
    rcases Finset.mem_insert.1 hi with rfl | his
    · exact Finset.subset_union_left
    · exact (ih his).trans Finset.subset_union_right

theorem proof_supp_subset (hW1 : NomSepAlg.W1 𝔸 L) (hx : BigJoin f s x)
    (h : ∀ i ∈ s, supp (𝔸 := 𝔸) (f i) ⊆ D) : supp x ⊆ D := by
  induction hx with
  | empty => rw [proof_supp_emp]; exact Finset.empty_subset D
  | @insert i s r x _ _ hj ih =>
    rw [hW1 _ _ _ hj]
    exact Finset.union_subset (h i (Finset.mem_insert_self i s))
      (ih fun j hjs => h j (Finset.mem_insert_of_mem hjs))

end BigJoin

end Names

end SSA
