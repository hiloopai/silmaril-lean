module

public import Silmaril.SSA.StageLink.Results.Thms
import Silmaril.SSA.Krishnaswami.Nom.Restriction.Part1.Thms

/-! Independent proofs for Neel Krishnaswami's stage proposal. -/

public section

universe u

namespace SSA.Pool.StageLink

open Nom
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml A A' Y : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y]

variable {G D : Finset 𝔸} {J₀ : Set (A × Part 𝔸 W Fml)}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {τ : A → A'}
  {z' : Y ⊕ A'} {p : Part 𝔸 W Fml}
  {u : Tree (thrSigF 𝔸 Fml S).R Y}

namespace Proofs

private theorem supported_of_fresh {X : Type u} [MulAction (FinPerm 𝔸) X] {x : X}
    (h : ∀ av : Finset 𝔸, ∃ j : Finset 𝔸, Disjoint j av ∧ Supports (↑(D ∪ j) : Set 𝔸) x) :
    Supports (↑D : Set 𝔸) x := by
  obtain ⟨j, -, hj⟩ := h ∅
  obtain ⟨k, hd, hk⟩ := h j
  apply (hj.inter hk).mono
  intro a ha
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp ha
  rcases Finset.mem_union.mp h₁ with h₁ | h₁
  · exact h₁
  rcases Finset.mem_union.mp h₂ with h₂ | h₂
  · exact h₂
  exact (Finset.disjoint_left.mp hd h₂ h₁).elim

theorem Rs.fresh_iff (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) (hg : G ⊆ D) (hp : supp (𝔸 := 𝔸) p ⊆ D) :
    (∀ av : Finset 𝔸, ∃ (z : Y ⊕ A) (j : Finset 𝔸),
      Disjoint j (av ∪ D) ∧ j = supp (𝔸 := 𝔸) z \ D ∧ Supports (↑(D ∪ j) : Set 𝔸) z ∧
      (z, p) ∈ sumPost Set.univ (Machine.namesPost J₀ (D ∪ j)) ∧
      Sum.map id τ z = z' ∧ u = Tree.go c z) ↔
    Rs G (Machine.namesPost J₀) c τ z' p u ∧ Supports (↑D : Set 𝔸) z' ∧ Supports (↑D : Set 𝔸) u := by
  constructor
  · intro h
    obtain ⟨z, j, -, -, -, hz, he, hu⟩ := h ∅
    refine ⟨(Rs.iff_exact hc ht hJ).mpr
      ⟨z, ⟨D ∪ j, hg.trans Finset.subset_union_left, hz⟩, he, hu⟩, ?_, ?_⟩
    · apply supported_of_fresh
      intro av
      obtain ⟨v, k, hd, -, hs, -, eq, -⟩ := h av
      refine ⟨k, hd.mono_right Finset.subset_union_left, ?_⟩
      rw [← eq]
      intro π hπ
      rw [read_supported ht π (fun a ha => hπ a (Finset.mem_union_left _ (hg ha))), hs π hπ]
    · apply supported_of_fresh
      intro av
      obtain ⟨v, k, hd, -, hs, -, -, eq⟩ := h av
      refine ⟨k, hd.mono_right Finset.subset_union_left, ?_⟩
      rw [eq]
      intro π hπ
      exact (hc.resume π (fun a ha => hπ a (Finset.mem_union_left _ (hg ha))) v).trans
        (congrArg (Tree.go c) (hs π hπ))
  · rintro ⟨hr, hv, hu⟩ av
    obtain ⟨z, hz, he, eq⟩ := (Rs.iff_exact hc ht hJ).mp hr
    obtain ⟨π, hπ, hd⟩ := exists_fresh_perm (supp z \ D) D (av ∪ D) Finset.sdiff_disjoint
    have hG : ∀ a ∈ G, π a = a := fun a ha => hπ a (hg ha)
    have hp' : π • p = p := smul_eq_of_fixes_supp fun a ha => hπ a (hp ha)
    rw [Finset.map_sdiff, map_supp, FinPerm.map_eq_of_fixes hπ] at hd
    let j := supp (𝔸 := 𝔸) (π • z) \ D
    have hj : supp (𝔸 := 𝔸) (π • z) ⊆ D ∪ j := by
      rw [show D ∪ j = D ∪ supp (π • z) from Finset.union_sdiff_self_eq_union]
      exact Finset.subset_union_right
    refine ⟨π • z, j, hd, rfl, supports_iff_supp.mpr hj, ?_, ?_, ?_⟩
    · have hm := Jr.smul hJ π hG hz
      rw [hp', Jr.namesPost_iff] at hm
      generalize π • z = v at hm ⊢
      cases v with
      | inl y => exact True.intro
      | inr a => exact ⟨hm, hp.trans Finset.subset_union_left⟩
    · rw [← read_supported ht π hG, he, hv π hπ]
    · exact (hu π hπ).symm.trans ((congrArg (π • ·) eq).trans (hc.resume π hG z))

end Proofs

end SSA.Pool.StageLink
