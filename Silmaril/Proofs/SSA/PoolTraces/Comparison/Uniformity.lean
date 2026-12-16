module

public import Silmaril.Proofs.SSA.PoolTraces.Comparison.Infinite
public import Silmaril.Proofs.SSA.PoolTraces.Comparison.Divergence

/-! Specialize the two state maps to a feedback map and the identity.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnif2.lean` at
`a71b579832bf8f7b353cd4e1b8583e1b9f59672a`. See `docs/ssa/guides/ssa-pool-comparison.md`. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem proof_keepsNames_of_leftInverse {sd : Finset 𝔸} (J₀ : Set (A × Part 𝔸 W Fml)) {τ : A → A'}
    {κ : A' → A} (hκ : FunSupports (↑sd : Set 𝔸) κ) (h : ∀ a, κ (τ a) = a) :
    KeepsNames sd J₀ τ := fun a p _ => by
  have h1 : supp a ⊆ sd ∪ supp (τ a) := by
    have := supp_subset (hκ.apply (τ a))
    rwa [h a] at this
  exact h1.trans Finset.subset_union_left

theorem UnifHyp.proof_loopHyp' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p) :
    MappedLoopHyp M sem J' J Set.univ sd c' c id τ where
  hW := H.hW
  hM := H.hM
  hE := H.hE
  hI := H.hI
  hsem := H.hsem
  hJ := H.hJ'
  hJ' := H.hJ
  hcs := H.hcs'
  hcs' := H.hcs
  hlam := fun _ _ _ => rfl
  hrho := H.hτs
  hc := H.hc'
  hc' := H.hc
  hK := fun _ _ _ _ _ => trivial
  hJK := fun _ _ _ => trivial
  hN := fun _ _ _ => Finset.subset_union_right.trans Finset.subset_union_left
  hKJ := fun D a b p _ _ hb heq _ _ => by
    obtain rfl : a = τ b := heq
    exact H.hτJ D b p hb
  hle := fun n D a b p hD _ hb heq _ hmR => by
    obtain rfl : a = τ b := heq
    rw [Tree.bind_rmap_id]
    exact Le.rounds_unif' H hle n hD hb hmR

theorem Le.proof_unif' (H : UnifHyp M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p := by
  have HL := H.proof_loopHyp' hle
  have hfin := showsFin_unif' H hle hsd ha hm
  have hτa := supports_ret_image (S := S) (Fml := Fml) H.hτs hsd ha
  refine ⟨Machine.SafeD.dagger H.hcs' H.hc' hsd hτa (H.hτJ D a p hm),
    Machine.SafeD.dagger H.hcs H.hc hsd ha hm, ⟨hfin.ends, hfin.covers, ?_, ?_⟩⟩
  · intro E _ D₁ q t T o hD hK _ hF q' hd
    exact proof_divAt_loop HL (hsd.trans hD) (hτa.mono (Finset.coe_subset.2 hD))
      (ha.mono (Finset.coe_subset.2 hD)) rfl (H.hJ' D D₁ hD (H.hτJ D a p hm)) (H.hJ D D₁ hD hm)
      hK hF q' hd
  · intro E _ D₁ q t T o hD hK _ hF hi
    exact proof_infs_loop HL (hsd.trans hD) (hτa.mono (Finset.coe_subset.2 hD))
      (ha.mono (Finset.coe_subset.2 hD)) rfl (H.hJ' D D₁ hD (H.hτJ D a p hm)) (H.hJ D D₁ hD hm)
      hK hF hi

theorem proof_keepsNames_fst_iff (sd : Finset 𝔸) (J₀ : Set ((A × A') × Part 𝔸 W Fml)) :
    KeepsNames sd J₀ Prod.fst ↔
      ∀ a b p, ((a, b), p) ∈ J₀ → supp b ⊆ sd ∪ supp a ∪ supp p := by
  constructor
  · intro h a b p hm
    have hab := h (a, b) p hm
    rw [supp_prod] at hab
    exact Finset.subset_union_right.trans hab
  · rintro h ⟨a, b⟩ p hm
    rw [supp_prod]
    exact Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left) (h a b p hm)

theorem MappedLoopHyp.proof_same {d : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (H : LoopHyp M sem J sd c d) :
    MappedLoopHyp M sem J J Set.univ sd c d id id := by
  have h : UnifHyp M sem J J sd d c id :=
    ⟨H.hW, H.hM, H.hE, H.hI, H.hsem, H.hJ, H.hJ, H.hcs', H.hcs,
      fun _ _ _ => rfl, H.hc', H.hc, fun _ _ _ hm => hm⟩
  apply h.proof_loopHyp'
  intro D a p hD ha hm
  rw [Tree.bind_rmap_id]
  exact H.hle D a p hD ha hm

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

theorem UnifHyp.proof_loopHyp (H : UnifHyp M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) :
    MappedLoopHyp M sem (Machine.namesPost J₀) J' J₀ sd c c' τ id where
  hW := H.hW
  hM := H.hM
  hE := H.hE
  hI := H.hI
  hsem := H.hsem
  hJ := H.hJ
  hJ' := H.hJ'
  hcs := H.hcs
  hcs' := H.hcs'
  hlam := H.hτs
  hrho := fun _ _ _ => rfl
  hc := H.hc
  hc' := H.hc'
  hK := hJ₀
  hJK := fun _ _ he => he.1
  hN := hN
  hKJ := fun _ _ _ _ _ hK _ _ _ hp => ⟨hK, hp⟩
  hle := fun n D a b p hD ha _ heq hmL _ => by
    obtain rfl : τ a = b := heq
    rw [Tree.bind_rmap_id]
    exact Le.rounds_unif H hle n hD ha hmL

theorem Le.proof_unif (H : UnifHyp M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      Le M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    Le M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  have HL := H.proof_loopHyp hJ₀ hN hle
  have hfin := showsFin_unif H hle hsd ha hm
  have hτa := supports_ret_image (S := S) (Fml := Fml) H.hτs hsd ha
  refine ⟨Machine.SafeD.dagger H.hcs H.hc hsd ha hm,
    Machine.SafeD.dagger H.hcs' H.hc' hsd hτa (H.hτJ D a p hm), ⟨hfin.ends, hfin.covers, ?_, ?_⟩⟩
  · intro E _ D₁ q t T o hD hK _ hF q' hd
    exact proof_divAt_loop HL (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD))
      (hτa.mono (Finset.coe_subset.2 hD)) rfl (H.hJ D D₁ hD hm) (H.hJ' D D₁ hD (H.hτJ D a p hm))
      hK hF q' hd
  · intro E _ D₁ q t T o hD hK _ hF hi
    exact proof_infs_loop HL (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD))
      (hτa.mono (Finset.coe_subset.2 hD)) rfl (H.hJ D D₁ hD hm) (H.hJ' D D₁ hD (H.hτJ D a p hm))
      hK hF hi

theorem Equiv.proof_unif (H : UnifHyp M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      Equiv M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    Equiv M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  ⟨Le.proof_unif H hJ₀ hN (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    Le.proof_unif' H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Names

end Pool

end SSA
