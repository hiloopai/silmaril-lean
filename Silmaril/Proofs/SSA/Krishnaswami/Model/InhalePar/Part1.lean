module

public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/InhalePar.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.InhalePar

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_havoc_supp (k l : 𝔸) :
    ∀ p ∈ ({single k (Val.num 0), hTwo k l} : Set (Heap 𝔸)),
      supp (𝔸 := 𝔸) p ⊆ ({k, l} : Finset 𝔸) := by
  intro p hp a ha
  rw [Finset.mem_insert, Finset.mem_singleton]
  rcases hp with rfl | hp
  · simp only [supp_single, Val.supp_num, Finset.mem_insert, Finset.notMem_empty, or_false] at ha
    exact Or.inl ha
  · obtain rfl := Set.mem_singleton_iff.1 hp
    have := supp_set_subset _ _ _ ha
    simp only [supp_single, Val.supp_num, Finset.mem_insert, Finset.mem_union,
      Finset.notMem_empty, or_false] at this
    tauto

omit [Infinite 𝔸] in
theorem proof_hTwo_val {k l : 𝔸} (hkl : k ≠ l) : (hTwo k l).val k = some (Val.num 1) := by
  rw [hTwo, set_val, ite_eq_right hkl, single_val, ite_eq_left rfl]

omit [Infinite 𝔸] in
theorem proof_hTwo_ne {k l : 𝔸} (hkl : k ≠ l) : hTwo k l ≠ single k (Val.num 0) := fun e => by
  have h1 := proof_hTwo_val hkl
  rw [e, single_val, ite_eq_left rfl] at h1
  exact absurd (Val.num.inj (Option.some.inj h1)) (by decide)

section Test

variable {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} (hsub : ∀ p ∈ 𝓟.sat (), supp (𝔸 := 𝔸) p ⊆ supp 𝓟)
  (hdet : 𝓟.Determinate) {c : Tree (GS 𝔸).R Unit} {w : Heap 𝔸}

include hsub hdet

theorem proof_exits_testT (hc : Tree.FinSupp 𝔸 c) {B : Finset 𝔸} {z : Unit} {w' : Heap 𝔸} :
    (HM 𝔸).Exits (testT 𝓟 c) w B z w' ↔
      (∃ p wp, p ∈ 𝓟.sat () ∧ Join w p wp) ∧ (HM 𝔸).Exits c w B z w' := by
  constructor
  · intro h
    obtain ⟨B₁, B₂, c₁, w₁, hs, hex, rfl⟩ := Machine.exits_node h
    obtain ⟨p, hp, hj, rfl, rfl⟩ := step_inhA_fix_inv hsub hs
    obtain ⟨B₃, B₄, c₂, w₂, hs₂, hex₂, rfl⟩ := Machine.exits_node hex
    obtain ⟨rfl, rfl, rfl⟩ := step_exhA_det hdet hp hj hs₂
    rw [Finset.empty_union, Finset.empty_union]
    exact ⟨⟨p, _, hp, hj⟩, hex₂⟩
  · rintro ⟨⟨p, wp, hp, hj⟩, hex⟩
    have := Machine.Exits.step (step_inhA_fix hsub hp hj)
      (Machine.Exits.step (step_exhA_fix hdet hp hj) hex)
    rwa [Finset.empty_union, Finset.empty_union] at this

theorem proof_faults_testT (h : (HM 𝔸).Faults (testT 𝓟 c) w) : (HM 𝔸).Faults c w := by
  rcases Machine.faults_node h with h0 | ⟨B, c₁, w₁, hs, hf⟩
  · exact (Option.some_ne_none _ h0).elim
  obtain ⟨p, hp, hj, rfl, -⟩ := step_inhA_fix_inv hsub hs
  rcases Machine.faults_node hf with h0 | ⟨B₂, c₂, w₂, hs₂, hf₂⟩
  · rw [step_exhA_eq hdet hp hj] at h0
    exact (Option.some_ne_none _ h0).elim
  obtain ⟨rfl, rfl, -⟩ := step_exhA_det hdet hp hj hs₂
  exact hf₂

theorem proof_diverges_testT (h : (HM 𝔸).Diverges (testT 𝓟 c) w) : (HM 𝔸).Diverges c w := by
  obtain ⟨B, c₁, w₁, hs, hd⟩ := Machine.diverges_node h
  obtain ⟨p, hp, hj, rfl, -⟩ := step_inhA_fix_inv hsub hs
  obtain ⟨B₂, c₂, w₂, hs₂, hd₂⟩ := Machine.diverges_node hd
  obtain ⟨rfl, rfl, -⟩ := step_exhA_det hdet hp hj hs₂
  exact hd₂

end Test

omit [Infinite 𝔸] in
theorem proof_ptFam_join {l : 𝔸} {n : ℕ} {w : Heap 𝔸} :
    (∃ p wp, p ∈ (ptFam l n).sat () ∧ Join w p wp) ↔ l ∉ w.dom := by
  constructor
  · rintro ⟨p, wp, hp, hj⟩ hl
    obtain rfl := Set.mem_singleton_iff.1 hp
    exact Finset.disjoint_left.1 hj.1 hl (Finset.mem_singleton_self l)
  · intro hl
    exact ⟨_, _, Set.mem_singleton _, join_single hl (Val.num n)⟩

theorem proof_hLM_supp (l m : 𝔸) :
    ∀ p ∈ ({hLM l m} : Set (Heap 𝔸)), supp (𝔸 := 𝔸) p ⊆ ({l, m} : Finset 𝔸) := by
  intro p hp a ha
  obtain rfl := Set.mem_singleton_iff.1 hp
  have := supp_set_subset _ _ _ ha
  simp only [supp_single, Val.supp_num, Finset.mem_insert, Finset.mem_union,
    Finset.notMem_empty, or_false] at this
  rw [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem proof_exits_c1 {l m : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {z : Unit} :
    (HM 𝔸).Exits (c1 l m) w B z w' ↔ (l ∉ w.dom ∧ m ∉ w.dom) ∧ B = ∅ ∧ w' = w := by
  unfold c1
  rw [proof_exits_testT (c := testT (ptFam l 0) (Tree.ret ())) (ptFam_sub m 0) (ptFam_determinate m 0)
      (by unfold testT; fin_supp),
    proof_exits_testT (c := Tree.ret ()) (ptFam_sub l 0) (ptFam_determinate l 0) (by fin_supp),
    proof_ptFam_join, proof_ptFam_join,
    (HM 𝔸).exits_ret_iff]
  constructor
  · rintro ⟨hm, hl, rfl, -, rfl⟩
    exact ⟨⟨hl, hm⟩, rfl, rfl⟩
  · rintro ⟨⟨hl, hm⟩, rfl, rfl⟩
    exact ⟨hm, hl, rfl, rfl, rfl⟩

theorem proof_pool_c1_c2 {l m : 𝔸} (hlm : l ≠ m) {u : Heap 𝔸} (hl : l ∉ u.dom) (hm : m ∉ u.dom)
    (D : Finset 𝔸) :
    (HM 𝔸).PExits D (c1 l m) (c2 l m) (u.set l (Val.num 0)) ∅ () () (u.set m (Val.num 0)) := by
  have hm0 : m ∉ (u.set l (Val.num 0)).dom := by
    rw [set_dom, Finset.mem_insert, not_or]
    exact ⟨fun e => hlm e.symm, hm⟩
  have hl2 : l ∉ (u.set m (Val.num 0)).dom := by
    rw [set_dom, Finset.mem_insert, not_or]
    exact ⟨hlm, hl⟩
  have j1 := join_single hm0 (Val.num 0)
  have j2 := join_single hl2 (Val.num 0)
  have j2' : Join (u.set m (Val.num 0)) (single l (Val.num 0))
      ((u.set l (Val.num 0)).set m (Val.num 0)) := by
    rw [set_comm u hlm]
    exact j2
  refine Machine.PExits.left_empty (step_inhA_fix (ptFam_sub m 0) (Set.mem_singleton _) j1) ?_
  refine Machine.PExits.left_empty
    (step_exhA_fix (ptFam_determinate m 0) (Set.mem_singleton _) j1) ?_
  refine Machine.PExits.right_empty (step_inhA_fix (ptFam_sub m 0) (Set.mem_singleton _) j1) ?_
  refine Machine.PExits.right_empty
    (step_exhA_fix (ptFam_determinate l 0) (Set.mem_singleton _) j2') ?_
  refine Machine.PExits.left_empty (step_inhA_fix (ptFam_sub l 0) (Set.mem_singleton _) j2) ?_
  refine Machine.PExits.left_empty
    (step_exhA_fix (ptFam_determinate l 0) (Set.mem_singleton _) j2) ?_
  exact Machine.PExits.ret _ _ _ _

theorem proof_exits_c2 {l m : 𝔸} (hlm : l ≠ m) {u : Heap 𝔸} (hl : l ∉ u.dom) (hm : m ∉ u.dom)
    {B : Finset 𝔸} {z : Unit} {w' : Heap 𝔸}
    (h : (HM 𝔸).Exits (c2 l m) (u.set l (Val.num 0)) B z w') : w' = u.set m (Val.num 0) := by
  have hm0 : m ∉ (u.set l (Val.num 0)).dom := by
    rw [set_dom, Finset.mem_insert, not_or]
    exact ⟨fun e => hlm e.symm, hm⟩
  have hl2 : l ∉ (u.set m (Val.num 0)).dom := by
    rw [set_dom, Finset.mem_insert, not_or]
    exact ⟨hlm, hl⟩
  have j2' : Join (u.set m (Val.num 0)) (single l (Val.num 0))
      ((u.set l (Val.num 0)).set m (Val.num 0)) := by
    rw [set_comm u hlm]
    exact join_single hl2 (Val.num 0)
  obtain ⟨B₁, B₂, c₁, w₁, hs, hex, -⟩ := Machine.exits_node h
  obtain ⟨p, hp, hj, rfl, -⟩ := step_inhA_fix_inv (ptFam_sub m 0) hs
  obtain rfl := Set.mem_singleton_iff.1 hp
  obtain rfl := join_func hj (join_single hm0 (Val.num 0))
  obtain ⟨B₃, B₄, c₂, w₂, hs₂, hex₂, -⟩ := Machine.exits_node hex
  obtain ⟨rfl, rfl, -⟩ := step_exhA_det (ptFam_determinate l 0) (Set.mem_singleton _) j2' hs₂
  exact ((HM 𝔸).exits_ret_iff.1 hex₂).2.2

end SSA.InhalePar
