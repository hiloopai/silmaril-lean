module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Defs

/-! Move the entire unreachable component at once. The two footprints
have equal values on their overlap and thus fit in a common whole.
Uses Neel Krishnaswami's finite permutations and standard heap. -/

public section
namespace SSA.BasePreservation.Visibility.Proofs

open Nom Ref SSA.Std SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {D : Finset N} {w u v : Heap N}

theorem of_disjoint (hw : Disjoint (supp (𝔸 := N) w) D) : NoIncoming D w :=
  fun _ _ _ e => hw.mono_left (Heap.supp_val_subset e)

theorem join (h : Join u v w) : NoIncoming D w ↔ NoIncoming D u ∧ NoIncoming D v := by
  refine ⟨fun k => ⟨fun _ _ n e => k _ _ n (Heap.join_val h e),
    fun _ _ n e => k _ _ n (Heap.join_val (join_comm h) e)⟩, ?_⟩
  rintro ⟨hu, hv⟩ a b k e
  rw [h.2] at e
  change (u.val a).or (v.val a) = some b at e
  cases z : u.val a with
  | none => exact hv _ _ k (by simpa [z] using e)
  | some t => exact hu _ _ k (by simpa [z] using e)

theorem smul (π : FinPerm N) (h : NoIncoming D w) : NoIncoming (D.map π.toEmbedding) (π • w) := by
  intro a b k e
  rw [Heap.smul_val] at e
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp e
  rw [← map_supp]
  exact (Finset.disjoint_map _).mpr (h _ _ (mt FinPerm.mem_map.mpr k) ht)

private def outside (p q : Heap N) : Heap N where
  dom := p.dom \ q.dom
  val k := if k ∈ q.dom then none else p.val k
  hdom k := by by_cases h : k ∈ q.dom <;> simp [h, p.hdom]

omit [Infinite N] in
private theorem common (h : ∀ a ∈ u.dom, a ∈ v.dom → u.val a = v.val a) :
    ∃ f g t, Join f u t ∧ Join g v t := by
  have j (p q : Heap N) : Join (outside q p) p (p.union q) := by
    refine join_comm ⟨Finset.disjoint_sdiff, Heap.ext_val (funext fun k => ?_)⟩
    cases e : p.val k <;> simp [Heap.union, outside, p.hdom, e]
  have e : u.union v = v.union u := by
    apply Heap.ext_val
    funext k
    change (u.val k).or (v.val k) = (v.val k).or (u.val k)
    by_cases a : k ∈ u.dom
    · by_cases b : k ∈ v.dom
      · rw [h k a b]
      · have z : v.val k = none := by simpa [v.hdom k] using b
        simp [z]
    · have z : u.val k = none := by simpa [u.hdom k] using a
      simp [z]
  exact ⟨_, _, _, j u v, e.symm ▸ j v u⟩

variable {Γ : Ctx sig} {A : sig.Ty} {P : Assn (model N) (A :: Γ)}
  {γ : (model N).env Γ} {a : (model N).ty A}

theorem functional (hf : (P.fam γ).Functional) (hp : w ∈ P.sat (γ, a))
    (hg : Disjoint (supp (𝔸 := N) γ) D) (hw : NoIncoming D w) :
    Disjoint (supp (𝔸 := N) a) D := by
  let F := supp (𝔸 := N) γ ∪ (supp w \ D)
  have hF : Disjoint D F := Finset.disjoint_union_right.mpr ⟨hg.symm, Finset.disjoint_sdiff⟩
  obtain ⟨π, fix, avoid⟩ := exists_fresh_perm D F (supp w ∪ supp a) hF
  have eqg : π • γ = γ := smul_eq_of_fixes_supp fun b hb => fix b (Finset.mem_union_left _ hb)
  have eqv (k : N) (h : k ∈ w.dom) (h' : k ∈ (π • w).dom) : w.val k = (π • w).val k := by
    have base : π⁻¹ k ∈ w.dom := FinPerm.mem_map.mp h'
    have out : π⁻¹ k ∉ D := fun t => Finset.disjoint_left.mp avoid (FinPerm.mem_map.mpr t)
      (Finset.mem_union_left _ (Heap.dom_subset_supp _ h))
    have same : π⁻¹ k = k := (fix _ (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨Heap.dom_subset_supp _ base, out⟩))).symm.trans (π.apply_inv_self k)
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp ((w.hdom k).mp h)
    have eqt : π • t = t := smul_eq_of_fixes_supp fun b hb =>
      fix b (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Heap.supp_val_subset ht hb, Finset.disjoint_left.mp (hw k t (same ▸ out) ht) hb⟩))
    rw [Heap.smul_val, same, ht, Option.map_some, eqt]
  obtain ⟨f, g, t, i, j⟩ := common eqv
  have moved := P.smul_mem π (γ, a) w hp
  change π • w ∈ P.sat (π • γ, π • a) at moved
  rw [eqg] at moved
  have same : π • a = a := hf j i moved hp
  refine Finset.disjoint_left.mpr fun k hk hd => ?_
  have h : π k ∈ supp (𝔸 := N) a := by rw [← same, mem_supp_smul, FinPerm.inv_apply_self]; exact hk
  exact Finset.disjoint_left.mp avoid (Finset.mem_map.mpr ⟨_, hd, rfl⟩) (Finset.mem_union_right _ h)

theorem reachable (hf : (P.fam γ).Functional) (hp : w ∈ P.sat (γ, a)) {b : N}
    (hb : b ∈ supp (𝔸 := N) a) : Reachable (supp γ) w b := by
  classical
  let D := (w.dom ∪ supp a).filter fun k => ¬ Reachable (supp γ) w k
  have hg : Disjoint (supp (𝔸 := N) γ) D := Finset.disjoint_left.mpr
    fun k hr h => (Finset.mem_filter.mp h).2 ⟨k, hr, .refl⟩
  have hw : NoIncoming D w := by
    intro k v hk e
    have key : k ∈ w.dom := (w.hdom k).mpr (by simp [e])
    have h : Reachable (supp γ) w k := Classical.byContradiction fun hn =>
      hk (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ key, hn⟩)
    cases v with
    | num n => simp [Val.supp_eq]
    | name x =>
      rw [Val.supp_eq, Val.names_name, Finset.disjoint_singleton_left]
      obtain ⟨r, hr, p⟩ := h
      exact fun d => (Finset.mem_filter.mp d).2 ⟨r, hr, p.tail e⟩
  exact Classical.byContradiction fun hn => Finset.disjoint_left.mp (functional hf hp hg hw)
    hb (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hb, hn⟩)

end SSA.BasePreservation.Visibility.Proofs
