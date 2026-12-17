module

public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Finite.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolUnif2.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLeRLoopRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifRuns.lean
   Revision e71045f52a7cb656dc32970dc2fde64ac5a110ec. See docs/ssa/ssa-v2/comparisons/krishnaswami-unif-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

/-! ## Uniformity -/

theorem UnifHypR.proof_loopHyp' (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p) :
    LoopHypRuns M sem J' J Set.univ sd c' c id τ where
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
    exact (LeRet.rounds_unif'_runs H hle n hD hb hmR).shows
  hfin := fun D a b p hD _ hb heq _ hmR => by
    obtain rfl : a = τ b := heq
    exact showsFin_unif'_runs H hle hD hb hmR

theorem LeRet.proof_unif'_runs (H : UnifHypR M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRet M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.dagger c' (τ a)) (Tree.dagger c a) p := by
  have HL := H.proof_loopHyp' hle
  have hfin := showsFin_unif'_runs H hle hsd ha hm
  have hτa := supports_ret_image (S := S) (Fml := Fml) H.hτs hsd ha
  refine ⟨H.valid_dagger' hsd hτa (H.hτJ D a p hm), H.valid_dagger hsd ha hm,
    ⟨hfin.ends, hfin.covers, ?_, ?_⟩, ?_⟩
  · intro E _ D₁ q t T o hD hK _ hF q' hd
    exact divAt_loop_runs HL (hsd.trans hD) (hτa.mono (Finset.coe_subset.2 hD))
      (ha.mono (Finset.coe_subset.2 hD)) rfl (H.hJ' D D₁ hD (H.hτJ D a p hm)) (H.hJ D D₁ hD hm)
      hK hF q' hd
  · intro E _ D₁ q t T o hD hK _ hF hi
    exact infs_loop_runs HL (hsd.trans hD) (hτa.mono (Finset.coe_subset.2 hD))
      (ha.mono (Finset.coe_subset.2 hD)) rfl (H.hJ' D D₁ hD (H.hτJ D a p hm)) (H.hJ D D₁ hD hm)
      hK hF hi
  · intro E _ D₁ q t T o hD hK hSp hF q' hs
    obtain ⟨n, hs'⟩ := stuck_cut (fun _ => ⊥) hs
    exact stuck_botCut n ((LeRet.unif_cutBot_runs H hle n hsd ha hm).stuck
      E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' hs')

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

theorem UnifHypR.proof_loopHyp (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) :
    LoopHypRuns M sem (Machine.namesPost J₀) J' J₀ sd c c' τ id where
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
    exact (LeRet.rounds_unif_runs H hle n hD ha hmL).shows
  hfin := fun D a b p hD ha _ heq hmL _ => by
    obtain rfl : τ a = b := heq
    exact showsFin_unif_runs H hle hD ha hmL

theorem LeRet.proof_unif_runs (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p := by
  have HL := H.proof_loopHyp hJ₀ hN hle
  have hfin := showsFin_unif_runs H hle hsd ha hm
  have hτa := supports_ret_image (S := S) (Fml := Fml) H.hτs hsd ha
  refine ⟨H.valid_dagger hsd ha hm, H.valid_dagger' hsd hτa (H.hτJ D a p hm),
    ⟨hfin.ends, hfin.covers, ?_, ?_⟩, ?_⟩
  · intro E _ D₁ q t T o hD hK _ hF q' hd
    exact divAt_loop_runs HL (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD))
      (hτa.mono (Finset.coe_subset.2 hD)) rfl (H.hJ D D₁ hD hm) (H.hJ' D D₁ hD (H.hτJ D a p hm))
      hK hF q' hd
  · intro E _ D₁ q t T o hD hK _ hF hi
    exact infs_loop_runs HL (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD))
      (hτa.mono (Finset.coe_subset.2 hD)) rfl (H.hJ D D₁ hD hm) (H.hJ' D D₁ hD (H.hτJ D a p hm))
      hK hF hi
  · intro E _ D₁ q t T o hD hK hSp hF q' hs
    obtain ⟨n, hs'⟩ := stuck_cut (fun x => Tree.dagger c' (τ x)) hs
    exact (LeRet.unif_cutOff_runs H hle n hsd ha hm).stuck
      E D₁ q t T o hD hK hSp (fits_one_iff.1 hF) q' hs'

theorem EquivRet.proof_unif_runs (H : UnifHypR M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      EquivRet M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ Machine.namesPost J₀ D) :
    EquivRet M sem D (Tree.dagger c a) (Tree.dagger c' (τ a)) p :=
  ⟨LeRet.proof_unif_runs H hJ₀ hN (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    LeRet.proof_unif'_runs H (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Names

end Pool

end SSA
