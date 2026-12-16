module

public import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Growth

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Chains.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {l : sig.LTy} {r : RTm (model N) Γ l .reg} {γ : (model N).env Γ}
  {w : Heap N} {k : ℕ} {D : Finset N}

private theorem cover_step {x : N} {v : Tm sig .pure Γ (.base .val)} {u : Heap N}
    (cover : supp γ ∪ supp w ⊆ w.dom ∪ D)
    (hj : Join (Heap.single x ((model N).val v γ)) w u) :
    supp ((γ, x) : (model N).env (.base .loc :: Γ)) ∪ supp u ⊆ u.dom ∪ D := by
  have hd : u.dom = insert x w.dom := by simp [Heap.join_dom hj]
  have hx : x ∈ u.dom ∪ D := by simp [hd]
  have h : supp γ ∪ supp w ⊆ u.dom ∪ D := by
    rw [hd]
    exact cover.trans (Finset.union_subset_union (Finset.subset_insert ..) (Finset.Subset.refl _))
  have hg := Finset.subset_union_left.trans h
  have hw := Finset.subset_union_right.trans h
  refine Finset.union_subset ?_ ((supp_join_subset hj).trans (Finset.union_subset ?_ hw))
  · rw [supp_cons (I := model N) (A := .base SBase.loc) γ x, supp_name]
    exact Finset.union_subset hg (Finset.singleton_subset_iff.mpr hx)
  · rw [Heap.supp_single]
    exact Finset.insert_subset hx ((supp_val v γ).trans hg)

private theorem run_pass (hc : Chain r) {H : (model N).lab l → Set (Heap N)}
    (hk : D.card ≤ k) (cover : supp γ ∪ supp w ⊆ w.dom ∪ D)
    (post : ∀ B a u, (model N).M.Exits (r.den γ) w B a u → Disjoint B (supp γ) → u ∈ H a) :
    Pass k r γ w H := by
  induction hc generalizing w with
  | ret v => exact post _ _ _ (.ret _ _) (Finset.disjoint_empty_left _)
  | alloc v _ ih =>
    refine ⟨D, hk, fun x hx u hj => ?_⟩
    have hd := Heap.not_mem_right hj (show x ∈ (Heap.single x _).dom by simp)
    have hf : x ∉ supp γ ∪ supp w := fun h => (Finset.mem_union.mp (cover h)).elim hd hx
    rw [Finset.mem_union, not_or] at hf
    refine ih (cover_step cover hj) (fun B a q he hB => ?_)
    rw [join_func hj (join_comm (Heap.join_single hd _))] at he
    refine post _ _ _ (.step (allocStep v _ γ w x hf.2 hf.1) he) ?_
    rw [supp_cons (I := model N) (A := .base SBase.loc) γ x, Finset.disjoint_union_right] at hB
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hf.1, hB.1⟩

theorem of_support (hc : Chain r) {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
    (ht : TypReg L r P) (hw : w ∈ P.sat γ)
    (bound : ((supp γ ∪ supp w) \ w.dom).card ≤ k) : Pass k r γ w (L.at γ) := by
  refine run_pass hc bound (fun x hx => ?_) (fun B a u he hB => ?_)
  · by_cases h : x ∈ w.dom
    · exact Finset.mem_union_left _ h
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  · obtain ⟨q, hj, hq⟩ := (ht γ).exits (L.supports_post γ) hw (join_emp w) he (by rwa [NomSepAlg.supp_emp, Finset.empty_union])
    rw [join_func hj (join_emp q)]
    exact hq

end SSA.TypedCompleteness.Chains.Proofs
