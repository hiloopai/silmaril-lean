module

public import Silmaril.SSA.StageLink.Defs
public import Silmaril.SSA.StageLink.Batches.Thms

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

variable {G : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
  {J₀ : Set (A × Part 𝔸 W Fml)} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {τ : A → A'} {z : Y ⊕ A} {z' : Y ⊕ A'} {p : Part 𝔸 W Fml}
  {u : Tree (thrSigF 𝔸 Fml S).R Y}

namespace Proofs

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem Jr.namesPost_iff :
    Jr G (Machine.namesPost J₀) z p ↔ (z, p) ∈ sumPost Set.univ J₀ := by
  cases z with
  | inl y => exact ⟨fun _ => True.intro, fun _ => ⟨G, subset_rfl, True.intro⟩⟩
  | inr a =>
    constructor
    · rintro ⟨D, -, h, -⟩
      exact h
    · intro h
      exact ⟨G ∪ supp p, Finset.subset_union_left, h, Finset.subset_union_right⟩

theorem Jr.smul (hJ : Supports (↑G : Set 𝔸) J₀) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a)
    (h : Jr G (Machine.namesPost J₀) z p) :
    Jr G (Machine.namesPost J₀) (π • z) (π • p) := by
  rw [Jr.namesPost_iff] at h ⊢
  cases z with
  | inl y => exact True.intro
  | inr a => exact hJ.smul_mem hπ (show (a, p) ∈ J₀ from h)

theorem Jr.smul_iff :
    (∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ (z : Y ⊕ A) p,
      Jr G (Machine.namesPost J₀) z p → Jr G (Machine.namesPost J₀) (π • z) (π • p)) ↔
    Supports (↑G : Set 𝔸) J₀ := by
  constructor
  · intro h
    apply supports_set
    rintro π hπ ⟨a, p⟩ ha
    have good : Jr G (Machine.namesPost J₀) (.inr a : Y ⊕ A) p := Jr.namesPost_iff.mpr ha
    exact Jr.namesPost_iff.mp (h π hπ _ _ good)
  · exact fun h π hπ _ _ good => Jr.smul h π hπ good

omit [Nominal 𝔸 A] in
theorem Rs.le_iff (R : (Y ⊕ A') → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) :
    (∀ z' p u, Rs G J c τ z' p u → R z' p u) ↔
      ∀ z p (π : FinPerm 𝔸), Jr G J z p →
        (∀ a ∈ G ∪ supp (𝔸 := 𝔸) (Sum.map id τ z) ∪ supp (𝔸 := 𝔸) p, π a = a) →
        R (Sum.map id τ z) p (π • Tree.go c z) := by
  constructor
  · intro h z p π hz hπ
    exact h _ _ _ ⟨z, π, hz, rfl, hπ, rfl⟩
  · rintro h _ p _ ⟨z, π, hz, rfl, hπ, rfl⟩
    exact h z p π hz hπ

omit [Nominal 𝔸 A] in
theorem Rs.inl_iff (y : Y) : Rs G J c τ (.inl y) p u ↔ u = Tree.ret y := by
  rw [Rs.iff_witness]
  constructor
  · rintro ⟨z, π, -, e, hπ, rfl⟩
    cases z with
    | inr a => cases e
    | inl b =>
      have eb : b = y := Sum.inl.inj e
      subst b
      have ey : π • (Sum.inl y : Y ⊕ A') = Sum.inl y :=
        smul_eq_of_fixes_supp fun _ ha => hπ _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
      change π • Tree.ret y = _
      rw [Tree.smul_ret]
      exact congrArg Tree.ret (Sum.inl.inj ey)
  · rintro rfl
    exact ⟨.inl y, 1, ⟨G, subset_rfl, True.intro⟩, rfl, fun _ _ => rfl, (one_smul _ _).symm⟩

omit [Infinite 𝔸] in
theorem read_supported (ht : FunSupports (↑G : Set 𝔸) τ) :
    FunSupports (↑G : Set 𝔸) (Sum.map (id : Y → Y) τ) := by
  intro π hπ z
  cases z with
  | inl y => rfl
  | inr a => exact congrArg Sum.inr (ht π hπ a)

theorem Rs.iff_exact (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) :
    Rs G (Machine.namesPost J₀) c τ z' p u ↔
      ∃ z, Jr G (Machine.namesPost J₀) z p ∧ Sum.map id τ z = z' ∧ u = Tree.go c z := by
  rw [Rs.iff_witness]
  constructor
  · rintro ⟨z, π, hz, he, hπ, hu⟩
    have hg : ∀ a ∈ G, π a = a :=
      fun a ha => hπ a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
    have hv : π • z' = z' :=
      smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
    have hp : π • p = p := smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_union_right _ ha)
    have hj := Jr.smul hJ π hg hz
    rw [hp] at hj
    refine ⟨π • z, hj, ?_, hu.trans (hc.resume π hg z)⟩
    rw [← read_supported ht π hg, he, hv]
  · rintro ⟨z, hz, he, rfl⟩
    exact ⟨z, 1, hz, he, fun _ _ => rfl, (one_smul _ _).symm⟩

theorem Rs.inr_iff (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) (a' : A') :
    Rs G (Machine.namesPost J₀) c τ (.inr a') p u ↔
      ∃ a, (a, p) ∈ J₀ ∧ τ a = a' ∧ u = Tree.dagger c a := by
  rw [Rs.iff_exact hc ht hJ]
  constructor
  · rintro ⟨z, hz, he, hu⟩
    cases z with
    | inl y => cases he
    | inr a => exact ⟨a, Jr.namesPost_iff.mp hz, Sum.inr.inj he, hu⟩
  · rintro ⟨a, ha, he, hu⟩
    exact ⟨.inr a, Jr.namesPost_iff.mpr ha, congrArg Sum.inr he, hu⟩

theorem Rs.smul (hc : FunSupports (↑G : Set 𝔸) c) (ht : FunSupports (↑G : Set 𝔸) τ)
    (hJ : Supports (↑G : Set 𝔸) J₀) (π : FinPerm 𝔸) (hπ : ∀ a ∈ G, π a = a)
    (h : Rs G (Machine.namesPost J₀) c τ z' p u) :
    Rs G (Machine.namesPost J₀) c τ (π • z') (π • p) (π • u) := by
  rw [Rs.iff_exact hc ht hJ] at h ⊢
  obtain ⟨z, hz, rfl, rfl⟩ := h
  exact ⟨π • z, Jr.smul hJ π hπ hz, (read_supported ht π hπ z).symm, hc.resume π hπ z⟩

omit [Nominal 𝔸 A] in
theorem Rs.rounds {n : ℕ} (hn : 0 < n) :
    Rs G J (Tree.rounds c n) τ = Rs G J c τ := by
  unfold Rs
  rw [Tree.go_rounds c hn]

end Proofs

end SSA.Pool.StageLink
