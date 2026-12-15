module

public import Silmaril.SSA.Krishnaswami.Model.GhostHeap.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/GhostHeap.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA.GhostHeap

open Nom SepAlg Heap

open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_step_faultA (w : Heap 𝔸) : (HM 𝔸).step faultA w = none := by
  show orFault (exhaleSet (A := Unit) botFam w) = none
  have : exhaleSet (A := Unit) (botFam : Fam 𝔸 Unit (Heap 𝔸)) w = ∅ := by
    ext o
    constructor
    · rintro ⟨a, w', p, -, hp, -⟩
      exact hp.elim
    · intro h
      exact h.elim
  rw [this]
  unfold orFault
  simp

theorem proof_fixFam_supports (P : Set (Heap 𝔸)) (s : Finset 𝔸)
    (h : ∀ p ∈ P, supp (𝔸 := 𝔸) p ⊆ s) : FunSupports (↑s : Set 𝔸) (fun _ : Unit => P) := by
  intro π hπ _
  show π • P = P
  ext q
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have hfix : ∀ p ∈ P, π • p = p := fun p hp =>
    smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (h p hp ha))
  constructor
  · intro hq
    have e : q = π⁻¹ • q := by
      have := hfix _ hq
      rwa [smul_inv_smul] at this
    rw [e]
    exact hq
  · intro hq
    have : π⁻¹ • q = q := by
      conv_lhs => rw [← hfix q hq]
      rw [inv_smul_smul]
    rwa [this]

theorem proof_supp_subset_supp_fam {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} {s : Finset 𝔸}
    (hs : ∀ q ∈ 𝓟.sat (), supp (𝔸 := 𝔸) q ⊆ s) {p : Heap 𝔸} (hp : p ∈ 𝓟.sat ()) :
    supp (𝔸 := 𝔸) p ⊆ supp 𝓟 := by
  intro a ha
  by_contra hn
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (s ∪ supp (𝔸 := 𝔸) 𝓟)
  rw [Finset.mem_union, not_or] at hz
  have hfix : FinPerm.swap a z • 𝓟 = 𝓟 := smul_eq_of_fixes_supp fun b hb =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hn (e ▸ hb)) (fun e => hz.2 (e ▸ hb))
  have hmem : FinPerm.swap a z • p ∈ (FinPerm.swap a z • 𝓟).sat () := by
    rw [Fam.smul_sat]
    exact Set.smul_mem_smul_set hp
  rw [hfix] at hmem
  refine hz.1 (hs _ hmem ?_)
  rw [mem_supp_smul, FinPerm.swap_inv, FinPerm.swap_apply_right]
  exact ha

theorem proof_inhaleSet_fix {𝓟 : Fam 𝔸 Unit (Heap 𝔸)}
    (hsub : ∀ p ∈ 𝓟.sat (), supp (𝔸 := 𝔸) p ⊆ supp 𝓟) (w : Heap 𝔸) :
    inhaleSet (A := Unit) 𝓟 w =
      {o | ∃ p wp, p ∈ 𝓟.sat () ∧ Join w p wp ∧ o = Res.mk ∅ ((), wp)} := by
  have h0 : ∀ p ∈ 𝓟.sat (), supp (𝔸 := 𝔸) ((), p) \ supp 𝓟 = ∅ := fun p hp => by
    rw [Finset.sdiff_eq_empty_iff_subset, supp_prod, supp_unit, Finset.empty_union]
    exact hsub p hp
  ext o
  constructor
  · rintro ⟨a, p, wp, hp, hj, -, rfl⟩
    exact ⟨p, wp, hp, hj, by rw [h0 p hp]⟩
  · rintro ⟨p, wp, hp, hj, rfl⟩
    exact ⟨(), p, wp, hp, hj, by rw [h0 p hp]; exact Finset.disjoint_empty_left _,
      by rw [h0 p hp]⟩

section Steps

variable {X : Type} [Nominal 𝔸 X]

theorem proof_step_inhA_inv {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} {κ : (GS 𝔸).R (inhA 𝓟) → Tree (GS 𝔸).R X}
    {w w' : Heap 𝔸} {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X}
    (h : (HM 𝔸).Step (Tree.node (inhA 𝓟) κ) w B c' w') :
    ∃ p, p ∈ 𝓟.sat () ∧ Join w p w' ∧ c' = κ () ∧ supp (𝔸 := 𝔸) p \ supp 𝓟 ⊆ B ∧
      Avoids B (Tree.node (inhA 𝓟) κ) := by
  obtain ⟨O, b, hstep, hmem, hsub, hav, hdw, rfl⟩ := h.node_inv
  obtain rfl : inhaleSet (A := Unit) 𝓟 w = O := Option.some.inj hstep
  have hdP : Disjoint B (supp (𝔸 := 𝔸) 𝓟) := by
    obtain ⟨s, hs, hds⟩ := hav
    have h1 : supp (𝔸 := 𝔸) (inhA 𝓟) ⊆ s := supp_subset (Tree.supports_node_act hs)
    have h2 : supp (𝔸 := 𝔸) (inhA 𝓟) = supp (𝔸 := 𝔸) 𝓟 := ActSig.supp_act _
    exact hds.mono_right (h2 ▸ h1)
  obtain ⟨p, h', hp, hj, hj', hB⟩ := inhaleSet_frame Heap.w1 (join_emp w) hmem hdP hdw
  obtain rfl := join_func (join_emp h') hj'
  refine ⟨p, hp, hj, rfl, fun a ha => hB ?_, hav⟩
  rw [Finset.mem_sdiff] at ha ⊢
  refine ⟨?_, ha.2⟩
  show a ∈ supp (𝔸 := 𝔸) ((b : Unit), p)
  rw [supp_prod]
  exact Finset.mem_union_right _ ha.1

theorem proof_step_inhA_fix_inv {𝓟 : Fam 𝔸 Unit (Heap 𝔸)}
    (hsub : ∀ p ∈ 𝓟.sat (), supp (𝔸 := 𝔸) p ⊆ supp 𝓟)
    {κ : (GS 𝔸).R (inhA 𝓟) → Tree (GS 𝔸).R X} {w w' : Heap 𝔸} {B : Finset 𝔸}
    {c' : Tree (GS 𝔸).R X} (h : (HM 𝔸).Step (Tree.node (inhA 𝓟) κ) w B c' w') :
    ∃ p, p ∈ 𝓟.sat () ∧ Join w p w' ∧ c' = κ () ∧ B = ∅ := by
  obtain ⟨O, b, hstep, hmem, hB, -, -, rfl⟩ := h.node_inv
  obtain rfl : inhaleSet (A := Unit) 𝓟 w = O := Option.some.inj hstep
  rw [proof_inhaleSet_fix hsub] at hmem
  obtain ⟨p, wp, hp, hj, heq⟩ := hmem
  obtain ⟨e', rfl⟩ := res_eq_empty heq hB
  obtain ⟨-, rfl⟩ := Prod.mk.inj e'
  exact ⟨p, hp, hj, rfl, rfl⟩

theorem proof_step_exhA_inv {𝓟 : Fam 𝔸 Unit (Heap 𝔸)} {κ : (GS 𝔸).R (exhA 𝓟) → Tree (GS 𝔸).R X}
    {w w' : Heap 𝔸} {B : Finset 𝔸} {c' : Tree (GS 𝔸).R X}
    (h : (HM 𝔸).Step (Tree.node (exhA 𝓟) κ) w B c' w') :
    ∃ p, p ∈ 𝓟.sat () ∧ Join w' p w ∧ c' = κ () ∧ B = ∅ := by
  obtain ⟨O, b, hstep, hmem, hB, -, -, rfl⟩ := h.node_inv
  obtain rfl : exhaleSet (A := Unit) 𝓟 w = O := orFault_eq_some hstep
  obtain ⟨a, w'', p, hj, hp, heq⟩ := hmem
  have h0 : supp (𝔸 := 𝔸) a \ (supp 𝓟 ∪ supp w) = ∅ := by
    rw [supp_unit, Finset.empty_sdiff]
  rw [h0] at heq
  obtain ⟨e', rfl⟩ := res_eq_empty heq hB
  obtain ⟨-, rfl⟩ := Prod.mk.inj e'
  exact ⟨p, hp, hj, rfl, rfl⟩

theorem proof_step_freeA_fix {l : 𝔸} {c : Tree (GS 𝔸).R X} {w : Heap 𝔸} (hl : l ∈ w.dom)
    (hc : Tree.FinSupp 𝔸 c := by fin_supp) :
    (HM 𝔸).Step (Tree.node (freeA l) fun _ => c) w ∅ c (w.erase l) :=
  Machine.Step.node_fin (b := Tick.tick) (Tree.finSupp_node_const _ hc)
    (O := ({Res.mk ∅ (Tick.tick, w.erase l)} : Set (Res 𝔸 (Tick × Heap 𝔸))))
    (by rw [step_freeA, ite_eq_left hl]; rfl)
    (Set.mem_singleton _)

end Steps

theorem proof_ptFam_sub (l : 𝔸) (n : ℕ) :
    ∀ p ∈ (ptFam l n).sat (), supp (𝔸 := 𝔸) p ⊆ supp (ptFam l n) := fun p hp =>
  proof_supp_subset_supp_fam (s := {l}) (fun q hq => by
    rw [Set.mem_singleton_iff.1 hq, supp_single, Val.supp_num]
    rfl) hp

omit [Infinite 𝔸] in
theorem proof_ptFam_determinate (l : 𝔸) (n : ℕ) : (ptFam l n).Determinate := by
  intro w w₁ p₁ w₂ p₂ a₁ a₂ hj₁ hj₂ hp₁ hp₂
  obtain rfl := Set.mem_singleton_iff.1 hp₁
  obtain rfl := Set.mem_singleton_iff.1 hp₂
  exact ⟨rfl, join_cancel hj₁ hj₂⟩

end SSA.GhostHeap
