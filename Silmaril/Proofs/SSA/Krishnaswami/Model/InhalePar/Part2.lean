module

public import Silmaril.SSA.Krishnaswami.Model.InhalePar.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/InhalePar.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.InhalePar

open Nom SepAlg Heap

open GhostHeap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_havocFam_determinate {k l : 𝔸} (hkl : k ≠ l) : (havocFam k l).Determinate := by
  intro w w₁ p₁ w₂ p₂ a₁ a₂ hj₁ hj₂ hp₁ hp₂
  have h0 : (single k (Val.num 0)).val k = some (Val.num 0) := by rw [single_val, ite_eq_left rfl]
  have hne : ∀ {w₁ w₂ : Heap 𝔸}, Join w₁ (single k (Val.num 0)) w → Join w₂ (hTwo k l) w →
      False := fun j₁ j₂ => by
    have e₁ := join_val (join_comm j₁) h0
    have e₂ := join_val (join_comm j₂) (hTwo_val hkl)
    exact absurd (Val.num.inj (Option.some.inj (e₁.symm.trans e₂))) (by decide)
  rcases mem_havocFam.1 hp₁ with rfl | rfl <;> rcases mem_havocFam.1 hp₂ with rfl | rfl
  · exact ⟨rfl, join_cancel hj₁ hj₂⟩
  · exact (hne hj₁ hj₂).elim
  · exact (hne hj₂ hj₁).elim
  · exact ⟨rfl, join_cancel hj₁ hj₂⟩

theorem proof_inhale_start {k l : 𝔸} (hkl : k ≠ l) {p wp : Heap 𝔸} (hp : p ∈ (havocFam k l).sat ())
    (hj : Join (single l (Val.num 5)) p wp) : wp = hStart k l := by
  rcases mem_havocFam.1 hp with rfl | rfl
  · exact join_func hj (join_start hkl)
  · exfalso
    have h1 : l ∈ (single l (Val.num 5)).dom := Finset.mem_singleton_self l
    have h2 : l ∈ (hTwo k l).dom := Finset.mem_insert_self _ _
    exact Finset.disjoint_left.1 hj.1 h1 h2

theorem proof_inhale_before {k l : 𝔸} (hkl : k ≠ l) :
    inhaleSet (A := Unit) (havocFam k l) (single l (Val.num 5)) =
      {Res.mk ∅ ((), hStart k l)} := by
  rw [inhaleSet_fix (havocFam_sub k l)]
  ext o
  constructor
  · rintro ⟨p, wp, hp, hj, rfl⟩
    obtain rfl := proof_inhale_start hkl hp hj
    exact Set.mem_singleton _
  · intro ho
    obtain rfl := Set.mem_singleton_iff.1 ho
    exact ⟨_, _, mem_havocFam.2 (Or.inl rfl), join_start hkl, rfl⟩

theorem proof_inhale_after (k l : 𝔸) :
    inhaleSet (A := Unit) (havocFam k l) (emp : Heap 𝔸) =
      {Res.mk ∅ ((), single k (Val.num 0)), Res.mk ∅ ((), hTwo k l)} := by
  rw [inhaleSet_fix (havocFam_sub k l)]
  ext o
  constructor
  · rintro ⟨p, wp, hp, hj, rfl⟩
    obtain rfl := join_func hj (join_comm (join_emp p))
    rcases mem_havocFam.1 hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | ho)
    · exact ⟨_, _, mem_havocFam.2 (Or.inl rfl), join_comm (join_emp _), rfl⟩
    · obtain rfl := Set.mem_singleton_iff.1 ho
      exact ⟨_, _, mem_havocFam.2 (Or.inr rfl), join_comm (join_emp _), rfl⟩

theorem proof_exits_havocT {k l : 𝔸} (hkl : k ≠ l) {B : Finset 𝔸} {z : Unit} {w' : Heap 𝔸}
    (h : (HM 𝔸).Exits (havocT k l) (hStart k l) B z w') : w' = hStart k l := by
  obtain ⟨B₁, B₂, c₁, w₁, hs, hex, -⟩ := Machine.exits_node h
  obtain ⟨rfl, rfl, -⟩ := step_exhA_det (proof_havocFam_determinate hkl)
    (mem_havocFam.2 (Or.inl rfl)) (join_start hkl) hs
  obtain ⟨B₁, B₂, c₁, w₁, hs, hex, -⟩ := Machine.exits_node hex
  obtain ⟨p, hp, hj, rfl, -⟩ := step_inhA_fix_inv (havocFam_sub k l) hs
  obtain rfl := proof_inhale_start hkl hp hj
  exact ((HM 𝔸).exits_ret_iff.1 hex).2.2

theorem proof_seq_exit {k l : 𝔸} (hkl : k ≠ l) {D D' B₂ B₁ : Finset 𝔸} {x y : Unit} {w₂ w' : Heap 𝔸}
    (h₂ : (HM 𝔸).ExitsD D (havocT k l) (hStart k l) B₂ y w₂)
    (h₁ : (HM 𝔸).ExitsD D' (freeT l) w₂ B₁ x w') : w' = single k (Val.num 0) := by
  obtain rfl := proof_exits_havocT hkl h₂.exits
  have hl : l ∈ (hStart k l).dom := by
    rw [hStart, set_dom]
    exact Finset.mem_insert_self _ _
  rw [exits_freeT hl h₁.exits, hStart, erase_set]
  rw [single_dom, Finset.mem_singleton]
  exact fun e => hkl e.symm

theorem proof_pool_exit {k l : 𝔸} (hkl : k ≠ l) (D : Finset 𝔸) :
    (HM 𝔸).PExits D (freeT l) (havocT k l) (hStart k l) ∅ () () (hTwo k l) := by
  refine Machine.PExits.right_empty (step_exhA_fix (proof_havocFam_determinate hkl)
    (mem_havocFam.2 (Or.inl rfl)) (join_start hkl)) ?_
  refine Machine.PExits.left_empty (step_freeA_fix (l := l)
    (by rw [single_dom]; exact Finset.mem_singleton_self l)) ?_
  have e : (single l (Val.num 5)).erase l = (emp : Heap 𝔸) :=
    erase_set (h := Heap.empty) (Finset.notMem_empty l) _
  rw [e]
  refine Machine.PExits.right_empty (step_inhA_fix (havocFam_sub k l)
    (mem_havocFam.2 (Or.inr rfl)) (join_comm (join_emp (hTwo k l)))) ?_
  exact Machine.PExits.ret _ _ _ _

theorem proof_bothFam_determinate (l m : 𝔸) : (bothFam l m).Determinate := by
  intro w w₁ p₁ w₂ p₂ a₁ a₂ hj₁ hj₂ hp₁ hp₂
  obtain rfl : p₁ = hLM l m := hp₁
  obtain rfl : p₂ = hLM l m := hp₂
  exact ⟨rfl, join_cancel hj₁ hj₂⟩

theorem proof_bothFam_join {l m : 𝔸} {w : Heap 𝔸} :
    (∃ p wp, p ∈ (bothFam l m).sat () ∧ Join w p wp) ↔ l ∉ w.dom ∧ m ∉ w.dom := by
  have hd : (hLM l m).dom = insert m {l} := rfl
  constructor
  · rintro ⟨p, wp, hp, hj⟩
    obtain rfl : p = hLM l m := hp
    have := hj.1
    rw [hd] at this
    exact ⟨fun hl => Finset.disjoint_left.1 this hl (by simp),
      fun hm => Finset.disjoint_left.1 this hm (by simp)⟩
  · rintro ⟨hl, hm⟩
    refine ⟨hLM l m, union w (hLM l m), rfl, ?_, rfl⟩
    rw [hd, Finset.disjoint_right]
    intro a ha
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hm
    · exact hl

theorem proof_exits_c1' {l m : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {z : Unit} :
    (HM 𝔸).Exits (c1' l m) w B z w' ↔ (l ∉ w.dom ∧ m ∉ w.dom) ∧ B = ∅ ∧ w' = w := by
  unfold c1'
  rw [exits_testT (c := Tree.ret ()) (bothFam_sub l m) (proof_bothFam_determinate l m) (by fin_supp),
    proof_bothFam_join,
    (HM 𝔸).exits_ret_iff]
  constructor
  · rintro ⟨h, rfl, -, rfl⟩
    exact ⟨h, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h, rfl, rfl, rfl⟩

theorem proof_not_faults_c1' (l m : 𝔸) (w : Heap 𝔸) : ¬ (HM 𝔸).Faults (c1' l m) w := fun h =>
  Machine.not_faults_ret _ (faults_testT (bothFam_sub l m) (proof_bothFam_determinate l m) h)

theorem proof_not_diverges_c1' (l m : 𝔸) (w : Heap 𝔸) : ¬ (HM 𝔸).Diverges (c1' l m) w := fun h =>
  Machine.not_diverges_ret _ (diverges_testT (bothFam_sub l m) (proof_bothFam_determinate l m) h)

theorem proof_c1_out (l m : 𝔸) (w : Heap 𝔸) : (HM 𝔸).out (c1 l m) w = (HM 𝔸).out (c1' l m) w := by
  unfold Machine.out
  rw [ite_eq_right (not_faults_c1 l m w), ite_eq_right (proof_not_faults_c1' l m w)]
  congr 1
  ext o
  constructor
  · rintro (⟨B, x, w', hex, rfl⟩ | ⟨hd, -⟩)
    · exact Or.inl ⟨B, x, w', proof_exits_c1'.2 (exits_c1.1 hex), rfl⟩
    · exact (not_diverges_c1 l m w hd).elim
  · rintro (⟨B, x, w', hex, rfl⟩ | ⟨hd, -⟩)
    · exact Or.inl ⟨B, x, w', exits_c1.2 (proof_exits_c1'.1 hex), rfl⟩
    · exact (proof_not_diverges_c1' l m w hd).elim

theorem proof_c1'_no_step {l m : 𝔸} {w w' : Heap 𝔸} {B : Finset 𝔸} {c' : Tree (GS 𝔸).R Unit}
    (h : l ∈ w.dom ∨ m ∈ w.dom) : ¬ (HM 𝔸).Step (c1' l m) w B c' w' := by
  intro hs
  obtain ⟨p, hp, hj, -, -⟩ := step_inhA_fix_inv (bothFam_sub l m) hs
  have := (proof_bothFam_join (l := l) (m := m)).1 ⟨p, w', hp, hj⟩
  rcases h with h | h
  · exact this.1 h
  · exact this.2 h

theorem proof_pool_c1'_c2 {l m : 𝔸} (hlm : l ≠ m) (u : Heap 𝔸) (D B : Finset 𝔸) (x y : Unit)
    (w' : Heap 𝔸) :
    ¬ (HM 𝔸).PExits D (c1' l m) (c2 l m) (u.set l (Val.num 0)) B x y w' := by
  intro h
  rcases Machine.pExits_node h with ⟨_, _, _, _, hs, _⟩ | ⟨B₁, B', c₂', w₁, hs, h⟩
  · exact proof_c1'_no_step (Or.inl (Finset.mem_insert_self _ _)) hs
  obtain ⟨p, hp, hj, rfl, -⟩ := step_inhA_fix_inv (ptFam_sub m 0) hs
  obtain rfl := Set.mem_singleton_iff.1 hp
  have hl1 : l ∈ w₁.dom := by
    rw [join_dom hj]
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  have hm1 : m ∈ w₁.dom := by
    rw [join_dom hj]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self m)
  rcases Machine.pExits_node h with ⟨_, _, _, _, hs, _⟩ | ⟨B₂, B'', c₂'', w₂, hs, h⟩
  · exact proof_c1'_no_step (Or.inl hl1) hs
  obtain ⟨p, hp, hj₂, rfl, -⟩ := step_exhA_inv hs
  obtain rfl := Set.mem_singleton_iff.1 hp
  have hm2 : m ∈ w₂.dom := by
    rw [join_dom hj₂, Finset.mem_union] at hm1
    rcases hm1 with h | h
    · exact h
    · exact (hlm (Finset.mem_singleton.1 h).symm).elim
  obtain ⟨_, _, _, _, hs, _⟩ := Machine.pExits_node_ret h
  exact proof_c1'_no_step (Or.inr hm2) hs

end SSA.InhalePar
