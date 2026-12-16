module

public import Silmaril.SSA.Krishnaswami.Par.Div.Thms
public import Silmaril.SSA.Krishnaswami.Run.Agree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Agree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem _root_.SSA.Nom.Res.proof_mk_pair_congr {B₁ B₁' B₂ F : Finset 𝔸} {x x' : X} {y : Y} {w w' : W}
    (h : Res.mk B₁ (x, w) = Res.mk B₁' (x', w')) (hB : Disjoint B₁ F) (hB' : Disjoint B₁' F)
    (hy : supp y ⊆ F) (hB₂ : B₂ ⊆ F) :
    Res.mk (B₂ ∪ B₁) ((x, y), w) = Res.mk (B₂ ∪ B₁') ((x', y), w') := by
  obtain ⟨π, hπ, hF, hfix, hmem⟩ := Res.exists_perm_of_mk_eq h F hB hB'
  have hπy : π • y = y := smul_eq_of_fixes_supp fun a ha => hF a (hy ha)
  have hx : π • x = x' := congrArg Prod.fst hπ
  have hw : π • w = w' := congrArg Prod.snd hπ
  rw [Res.mk_eq_mk]
  refine ⟨π, ?_, fun a ha => ?_⟩
  · change ((π • x, π • y), π • w) = ((x', y), w')
    rw [hx, hπy, hw]
  · change a ∈ supp (𝔸 := 𝔸) ((x, y), w) at ha
    by_cases haF : a ∈ F
    · have hna : a ∉ B₁ := fun hb => Finset.disjoint_left.1 hB hb haF
      have hna' : a ∉ B₁' := fun hb => Finset.disjoint_left.1 hB' hb haF
      refine ⟨fun _ => hF a haF, ?_⟩
      rw [hF a haF]
      simp [hna, hna']
    · have hxw : a ∈ supp (𝔸 := 𝔸) (x, w) := by
        rw [supp_prod, supp_prod] at ha
        rw [supp_prod]
        simp only [Finset.mem_union] at ha ⊢
        rcases ha with (h | h) | h
        · exact Or.inl h
        · exact (haF (hy h)).elim
        · exact Or.inr h
      have hπa : π a ∉ B₂ := fun hb => by
        have h1 : π (π a) = π a := hF _ (hB₂ hb)
        exact haF (π.injective h1 ▸ hB₂ hb)
      have ha₂ : a ∉ B₂ := fun hb => haF (hB₂ hb)
      refine ⟨fun hn => hfix a hxw fun hb => hn (Finset.mem_union_right _ hb), ?_⟩
      change a ∈ B₂ ∪ B₁ ↔ π a ∈ B₂ ∪ B₁'
      simp only [Finset.mem_union, ha₂, hπa, false_or]
      exact hmem a hxw

theorem PReaches.proof_inv {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸} {c₁ e₁ : Tree S.R X}
    {c₂ e₂ : Tree S.R Y} {w w' : W} (h : M.PReaches D c₁ c₂ w e₁ e₂ w') :
    ∀ {h₁ h₂ u r₁ : W}, J c₁ h₁ → L c₂ h₂ → Join h₂ u r₁ → Join h₁ r₁ w →
      ∃ h₁' h₂' r₁', J e₁ h₁' ∧ L e₂ h₂' ∧ Join h₂' u r₁' ∧ Join h₁' r₁' w' := by
  induction h with
  | refl D c₁ c₂ w => exact fun hc₁ hc₂ hu hw => ⟨_, _, _, hc₁, hc₂, hu, hw⟩
  | step hps _ _ ih =>
    intro h₁ h₂ u r₁ hc₁ hc₂ hu hw
    cases hps with
    | left hs =>
      obtain ⟨h₁', hw', hc₁'⟩ := hJ.frame hc₁ hw hs
      exact ih hc₁' hc₂ hu hw'
    | right hs =>
      obtain ⟨r₂, hr₂, hw₂⟩ := join_swap hu hw
      obtain ⟨h₂', hw', hc₂'⟩ := hL.frame hc₂ hw₂ hs
      obtain ⟨r₁', hr₁', hw₁'⟩ := join_swap hr₂ hw'
      exact ih hc₁ hc₂' hr₁' hw₁'

theorem PExitsTo.proof_congr (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X} {h₁ u : W}
    (hagree : ∀ g w o, Join h₁ g w → M.ExitsTo c₁ w o → M.ExitsTo c₁' w o)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W} {s₁ s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s₁ ∪ s₂ ∪ supp w ⊆ D)
    {o : Res 𝔸 ((X × Y) × W)} (h : M.PExitsTo D c₁ c₂ w o) : M.PExitsTo D c₁' c₂ w o := by
  obtain ⟨B, x, y, w', hp, rfl⟩ := h
  obtain ⟨B₂, B₁, w₂, e₂, e₁, rfl⟩ := hp.seq hI hW hJ hL hc₁ hc₂ hu hw hs₁ hs₂ hD
  -- the state after the second thread is `h₁ · g`
  obtain ⟨r₂, hr₂, hw₂⟩ := join_swap hu hw
  obtain ⟨h₂', hj⟩ := hL.exits_frame e₂.exits hc₂ hw₂
  obtain ⟨g, -, hg⟩ := join_swap hr₂ hj
  obtain ⟨B₁', x', w'', e₁', heq⟩ := hagree _ _ _ hg ⟨B₁, x, w', e₁.exits, rfl⟩
  obtain ⟨B₁'', x'', w''', e₁'', heq'⟩ := e₁'.exitsD hE (D ∪ B₂)
  refine ⟨B₂ ∪ B₁'', x'', y, w''', PExits.of_seq e₂ e₁'', ?_⟩
  refine Res.proof_mk_pair_congr (F := D ∪ B₂) (heq.trans heq') e₁.disjoint e₁''.disjoint ?_
    Finset.subset_union_right
  intro a ha
  have := e₂.exits.supp_subset_union hI hs₂ (by rw [supp_prod]; exact Finset.mem_union_left _ ha)
  simp only [Finset.mem_union] at this ⊢
  rcases this with (h | h) | h
  · exact Or.inl (hD (by simp [h]))
  · exact Or.inl (hD (by simp [h]))
  · exact Or.inr h

theorem proof_par_agree (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hJ' : M.PersInv J') (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X} {h₁ u : W}
    (hagree : ∀ g w, Join h₁ g w → M.out c₁ w = M.out c₁' w)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W} {s₁ s₁' s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₁' : Supports (↑s₁' : Set 𝔸) c₁')
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s₁ ∪ s₁' ∪ s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o ↔ M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w ↔ M.PDiv D c₁' c₂ w) := by
  have hD₁ : s₁ ∪ s₂ ∪ supp w ⊆ D := fun a ha => hD (by
    simp only [Finset.mem_union] at ha ⊢; tauto)
  have hD₁' : s₁' ∪ s₂ ∪ supp w ⊆ D := fun a ha => hD (by
    simp only [Finset.mem_union] at ha ⊢; tauto)
  have key : ∀ g w, Join h₁ g w → (∀ o, M.ExitsTo c₁ w o ↔ M.ExitsTo c₁' w o) ∧
      (M.Diverges c₁ w ↔ M.Diverges c₁' w) := fun g w hj =>
    (out_eq_iff.1 (hagree g w hj)).2 (hJ.not_faults hc₁ hj)
  refine ⟨fun o => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact PExitsTo.proof_congr hE hI hW hJ hL (fun g w o hj => ((key g w hj).1 o).1) hc₁ hc₂ hu hw
      hs₁ hs₂ hD₁
  · exact PExitsTo.proof_congr hE hI hW hJ' hL (fun g w o hj => ((key g w hj).1 o).2) hc₁' hc₂ hu hw
      hs₁' hs₂ hD₁'
  · exact PDiv.congr hE hI hW hJ hL hs₁' (fun g w hj => (key g w hj).2.1) hc₁ hc₂ hu hw hs₁ hs₂
      hD₁
  · exact PDiv.congr hE hI hW hJ' hL hs₁ (fun g w hj => (key g w hj).2.2) hc₁' hc₂ hu hw hs₁'
      hs₂ hD₁'

end Machine

end SSA
