module

public import Silmaril.SSA.Krishnaswami.Par.Ghost.Thms
public import Silmaril.SSA.Krishnaswami.Par.Agree.Thms
public import Silmaril.SSA.Krishnaswami.Run.Triple.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Triple.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem PExits.proof_disjoint {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') : Disjoint B D := by
  induction h with
  | ret D x y w => exact Finset.disjoint_empty_left _
  | step _ hd _ ih =>
    rw [Finset.disjoint_union_left]
    exact ⟨hd, ih.mono_right Finset.subset_union_left⟩

theorem PersInv.proof_step_alone {J : Tree S.R X → W → Prop} (hJ : M.PersInv J) {c c' : Tree S.R X}
    {h g w w' h' : W} {B : Finset 𝔸} (hc : J c h) (hj : Join h g w) (hs : M.Step c w B c' w')
    (hj' : Join h' g w') : M.Step c h B c' h' :=
  hJ.move hc hj hs hj' (join_emp h) (join_emp h')
    (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)

theorem PExits.proof_proj {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {w w' : W} {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') :
    ∀ {h₁ h₂ u r₁ : W}, J c₁ h₁ → L c₂ h₂ → Join h₂ u r₁ → Join h₁ r₁ w →
      ∃ B₁ B₂ h₁' h₂' r₁', M.Exits c₁ h₁ B₁ x h₁' ∧ M.Exits c₂ h₂ B₂ y h₂' ∧
        Join h₂' u r₁' ∧ Join h₁' r₁' w' ∧ B₁ ⊆ B ∧ B₂ ⊆ B := by
  induction h with
  | ret D x y w =>
    intro h₁ h₂ u r₁ _ _ hu hw
    exact ⟨∅, ∅, h₁, h₂, r₁, Exits.ret x h₁, Exits.ret y h₂, hu, hw, subset_rfl, subset_rfl⟩
  | step hps _ _ ih =>
    intro h₁ h₂ u r₁ hc₁ hc₂ hu hw
    cases hps with
    | left hs =>
      obtain ⟨h₁', hw', hc₁'⟩ := hJ.frame hc₁ hw hs
      obtain ⟨B₁, B₂, k₁, k₂, r, e₁, e₂, hu', hw'', hB₁, hB₂⟩ := ih hc₁' hc₂ hu hw'
      exact ⟨_, B₂, k₁, k₂, r, Exits.step (hJ.proof_step_alone hc₁ hw hs hw') e₁, e₂, hu', hw'',
        Finset.union_subset_union_right hB₁, hB₂.trans Finset.subset_union_right⟩
    | right hs =>
      obtain ⟨r₂, hr₂, hw₂⟩ := join_swap hu hw
      obtain ⟨h₂', hw', hc₂'⟩ := hL.frame hc₂ hw₂ hs
      obtain ⟨r₁', hr₁', hw₁'⟩ := join_swap hr₂ hw'
      obtain ⟨B₁, B₂, k₁, k₂, r, e₁, e₂, hu', hw'', hB₁, hB₂⟩ := ih hc₁ hc₂' hr₁' hw₁'
      exact ⟨B₁, _, k₁, k₂, r, e₁, Exits.step (hL.proof_step_alone hc₂ hw₂ hs hw') e₂, hu', hw'',
        hB₁.trans Finset.subset_union_right, Finset.union_subset_union_right hB₂⟩

theorem proof_par_triple {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} (hT₁ : M.Triple c₁ P₁ Q₁)
    (hT₂ : M.Triple c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁)
    (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {h₁ h₂ u r₁ w : W} (hh₁ : h₁ ∈ P₁) (hh₂ : h₂ ∈ P₂)
    (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) {D : Finset 𝔸}
    (hD : sQ₁ ∪ sQ₂ ⊆ D) {B : Finset 𝔸} {x : X} {y : Y} {w' : W}
    (h : M.PExits D c₁ c₂ w B x y w') :
    ∃ h₁' h₂' r₁', Join h₂' u r₁' ∧ Join h₁' r₁' w' ∧ (x, h₁') ∈ Q₁ ∧ (y, h₂') ∈ Q₂ := by
  obtain ⟨B₁, B₂, h₁', h₂', r₁', e₁, e₂, hu', hw', hB₁, hB₂⟩ := h.proof_proj hJ hL hc₁ hc₂ hu hw
  have hBD := h.proof_disjoint
  have key : ∀ {s : Finset 𝔸} {B' : Finset 𝔸}, s ⊆ D → B' ⊆ B →
      Disjoint B' (supp (𝔸 := 𝔸) (SepAlg.emp : W) ∪ s) := by
    intro s B' hs hB'
    rw [NomSepAlg.supp_emp, Finset.empty_union]
    exact (hBD.mono_left hB').mono_right hs
  obtain ⟨k₁, hk₁, hm₁⟩ := hT₁.exits hQ₁ hh₁ (join_emp h₁) e₁
    (key (Finset.subset_union_left.trans hD) hB₁)
  obtain ⟨k₂, hk₂, hm₂⟩ := hT₂.exits hQ₂ hh₂ (join_emp h₂) e₂
    (key (Finset.subset_union_right.trans hD) hB₂)
  obtain rfl : h₁' = k₁ := join_func hk₁ (join_emp k₁)
  obtain rfl : h₂' = k₂ := join_func hk₂ (join_emp k₂)
  exact ⟨_, _, r₁', hu', hw', hm₁, hm₂⟩

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem proof_par_triple_ghost (hW1 : NomSepAlg.W1 𝔸 W)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (GAct El M₀) c₁) (hA₂ : Acts (GAct El M₀) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).Triple c₁ P₁ Q₁) (hT₂ : (M₀.withGhost El).Triple c₂ P₂ Q₂)
    {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂)
    {h₁ h₂ u r₁ w : W} (hh₁ : h₁ ∈ P₁) (hh₂ : h₂ ∈ P₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    {D : Finset 𝔸} (hD : sQ₁ ∪ sQ₂ ⊆ D) :
    (∀ e₁ e₂ w', (M₀.withGhost El).PReaches D c₁ c₂ w e₁ e₂ w' →
      (∀ a κ, e₁ = Tree.node a κ → (M₀.withGhost El).step a w' ≠ none) ∧
      (∀ a κ, e₂ = Tree.node a κ → (M₀.withGhost El).step a w' ≠ none)) ∧
    ∀ B x y w', (M₀.withGhost El).PExits D c₁ c₂ w B x y w' →
      ∃ h₁' h₂' r₁', Join h₂' u r₁' ∧ Join h₁' r₁' w' ∧ (x, h₁') ∈ Q₁ ∧ (y, h₂') ∈ Q₂ := by
  have hc₁ := (hT₁ h₁ hh₁ _ _ (join_emp h₁)).1
  have hc₂ := (hT₂ h₂ hh₂ _ _ (join_emp h₂)).1
  exact ⟨fun e₁ e₂ w' hr => hr.safe (withGhost_persInv hW1) (withGhost_persInv hW1)
      ⟨hA₁, hc₁⟩ ⟨hA₂, hc₂⟩ hu hw,
    fun B x y w' h => proof_par_triple (withGhost_persInv hW1) (withGhost_persInv hW1) hT₁ hT₂
      hQ₁ hQ₂ hh₁ hh₂ ⟨hA₁, hc₁⟩ ⟨hA₂, hc₂⟩ hu hw hD h⟩

end Ghost

end Machine

end SSA
