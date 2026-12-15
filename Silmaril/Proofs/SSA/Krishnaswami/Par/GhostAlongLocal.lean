module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongComm.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongLocal.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z] {a b : S.Act}

theorem LocalAct.proof_part_after (ha : M.LocalAct a) {h_a k h g w w' h' : W} {B : Finset 𝔸}
    {x : S.R a} (h0 : M.step a h_a ≠ none) (hk : Join h_a k h) (hj : Join h g w)
    (hs : M.Step (Tree.op a) w B (Tree.ret x) w') (hj' : Join h' g w') :
    ∃ h_a', Join h_a' k h' := by
  obtain ⟨O, x', hstep, hmem, hsub, hda, hdw, hx⟩ := step_op_iff.1 hs
  obtain rfl := Tree.ret_inj hx
  obtain ⟨kg, jkg, jw⟩ := join_assoc hk hj
  obtain ⟨h_a', ja'⟩ := ha.frame h0 jw hstep hmem hsub hda hdw
  obtain ⟨X, jX, jXg⟩ := join_assoc' ja' jkg
  rw [join_cancel hj' jXg]
  exact ⟨h_a', jX⟩

theorem proof_commAt_local (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (ha : M.LocalAct a)
    (hb : M.LocalAct b) {h_a h_b hab R w : W} (h0a : M.step a h_a ≠ none)
    (h0b : M.step b h_b ≠ none) (jab : Join h_a h_b hab) (jR : Join hab R w) {D : Finset 𝔸}
    (hbD : supp b ⊆ D) : M.CommAt a b D w := by
  intro B x w' B' y w₂ Oa Ob hsa hx hsub hd hsb hy hsub' hd'
  simp only [Finset.disjoint_union_right] at hd hd'
  obtain ⟨G_a, jbR, jaG⟩ := join_assoc jab jR
  obtain ⟨h_a', ja'⟩ := ha.frame h0a jaG hsa hx hsub hd.2 hd.1.2
  obtain ⟨Ra', jRa', jbw'⟩ := join_assoc jbR (join_comm ja')
  obtain ⟨h_b', jb'⟩ := hb.frame h0b jbw' hsb hy hsub' hd'.2 hd'.1.2
  obtain ⟨Ra, jRa, jbw⟩ := join_assoc jbR (join_comm jaG)
  have e_w := hW _ _ _ jbw
  have e_w' := hW _ _ _ jbw'
  have e_w'a := hW _ _ _ ja'
  have e_wa := hW _ _ _ jaG
  have e_w₂ := hW _ _ _ jb'
  have hB'Ra : Disjoint B' (supp Ra) := hd'.1.1.2.mono_right (by
    rw [e_w]
    exact Finset.subset_union_right)
  obtain ⟨v, Ob', jbv, hsb', hy'⟩ :=
    hb.move h0b jbw' hsb hy hsub' hd'.2 hd'.1.2 jb' jbw hB'Ra
  obtain ⟨G_a₂, jRb', jav⟩ := join_assoc (join_comm jRa) (join_comm jbv)
  have e_v := hW _ _ _ jbv
  have e_va := hW _ _ _ jav
  -- the names of the result of `b`, in the first state
  have hyv : ∀ n ∈ supp (𝔸 := 𝔸) (y, v), n ∈ B' ∨ n ∈ supp b ∨ n ∈ supp w := fun n hn => by
    by_cases hnB : n ∈ B'
    · exact Or.inl hnB
    · have h1 : n ∈ supp (𝔸 := 𝔸) (Res.mk B' (y, v)) := by
        rw [Res.supp_mk, Finset.mem_sdiff]
        exact ⟨hn, hnB⟩
      have h2 := hI b w Ob' hsb' _ hy' h1
      rw [Finset.mem_union] at h2
      exact Or.inr h2
  have hBv : ∀ n ∈ B, n ∉ supp (𝔸 := 𝔸) (y, v) := fun n hn hnv => by
    rcases hyv n hnv with h1 | h1 | h1
    · exact Finset.disjoint_left.1 hd'.1.1.1.1.2 h1 hn
    · exact Finset.disjoint_left.1 hd.1.1 hn (hbD h1)
    · exact Finset.disjoint_left.1 hd.1.2 hn h1
  have hBG : Disjoint B (supp G_a₂) := Finset.disjoint_left.2 fun n hn hnG => hBv n hn (by
    rw [supp_prod, Finset.mem_union, e_va, Finset.mem_union]
    exact Or.inr (Or.inr hnG))
  obtain ⟨w₂'', Oa', ja₂, hsa', hx'⟩ :=
    ha.move h0a jaG hsa hx hsub hd.2 hd.1.2 ja' jav hBG
  -- the last state is the same
  obtain ⟨X, jX, jaX⟩ := join_assoc (join_comm jRa') (join_comm jb')
  rw [join_func jX jRb'] at jaX
  rw [join_func ja₂ jaX] at hx'
  have e_w₂a := hW _ _ _ jaX
  refine ⟨v, Ob', Oa', hsb', hy', hsa', hx', ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.2 fun n hn hny => hBv n hn (by
      rw [supp_prod, Finset.mem_union]
      exact Or.inl hny)
  · intro n hn
    have h1 := hsub hn
    rw [supp_prod, Finset.mem_union] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · rw [e_w'a, Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · rw [e_w₂a, Finset.mem_union]
        exact Or.inr (Or.inl h1)
      · refine (Finset.disjoint_left.1 hd.1.2 hn ?_).elim
        rw [e_wa, Finset.mem_union]
        exact Or.inr h1
  · intro n hn
    have h1 := hsub' hn
    rw [supp_prod, Finset.mem_union] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · rw [e_w₂, Finset.mem_union] at h1
      rcases h1 with h1 | h1
      · rw [e_v, Finset.mem_union]
        exact Or.inr (Or.inl h1)
      · refine (Finset.disjoint_left.1 hd'.1.2 hn ?_).elim
        rw [e_w', Finset.mem_union]
        exact Or.inr h1

variable {f : S.R a → S.R b → Z}

theorem proof_refNom_commute_local (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hf : ∀ (π : FinPerm 𝔸) x y, π • f x y = f (π • x) (π • y)) {s : Finset 𝔸}
    {h h_a h_b hab r : W} (hsa : supp a ⊆ s) (hsb : supp b ⊆ s) (hh : supp h ⊆ s)
    (ha : M.LocalAct a) (hb : M.LocalAct b) (h0a : M.step a h_a ≠ none)
    (h0b : M.step b h_b ≠ none) (jab : Join h_a h_b hab) (jr : Join hab r h)
    (hnb : ∀ w O, M.step b w = some O → O.Nonempty) :
    M.RefNom s (two a b f) (two b a fun y x => f x y) h := by
  obtain ⟨br, jbr, jah⟩ := join_assoc jab jr
  obtain ⟨ar, -, jbh⟩ := join_assoc (join_comm jab) jr
  refine refNom_two_advance hE hI hW hf hsa hsb hh hb.persAct (hb.safe h0b jbh) ?_ ?_
  · intro g w hj
    obtain ⟨R, -, jR⟩ := join_assoc jr hj
    exact proof_commAt_local hI hW ha hb h0a h0b jab jR hsb
  · intro g w B x w' h' hj hs hj'
    obtain ⟨h_a', ja'⟩ := ha.proof_part_after h0a jah hj hs hj'
    obtain ⟨ra, -, jbh'⟩ := join_assoc jbr (join_comm ja')
    have h0b' : M.step b h' ≠ none := hb.safe h0b jbh'
    refine ⟨h0b', ?_, ?_⟩
    · have h1 := hb.safe h0b' hj'
      obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 h1
      exact ⟨O, hO, hnb _ _ hO⟩
    · intro g₁ w₁ B' y w₁' h'' hj₁ hs₁ hj₁' g' hB' ⟨w₂, hj₂⟩
      obtain ⟨Ob, y', hstep, hmem, hsub, hda, hdw, hy⟩ := step_op_iff.1 hs₁
      obtain rfl := Tree.ret_inj hy
      obtain ⟨w₂', -, j, -⟩ := hb.move h0b' hj₁ hstep hmem hsub hda hdw hj₁' hj₂ hB'
      exact ⟨w₂', j⟩

end Machine

end SSA
