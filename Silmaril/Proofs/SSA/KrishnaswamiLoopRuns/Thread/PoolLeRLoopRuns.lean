module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.RunCong.Interface.PoolLeRLoopRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRLoopRuns.lean
   Revision 5681a2c5c2862dfde90b9e54086289850220bc8f.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {sd : Finset 𝔸} {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}

section Loop

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
  (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
  (hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
  (hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
  (hle : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    LeRet M sem D (c a) (c' a) p)

include hW hM hE hI hsem hJ hcs hcs' hc hc' hle

theorem LoopHypRuns.proof_lr_same_runs : LoopHypRuns M sem J J Set.univ sd c c' id id where
  hW := hW
  hM := hM
  hE := hE
  hI := hI
  hsem := hsem
  hJ := hJ
  hJ' := hJ
  hcs := hcs
  hcs' := hcs'
  hlam := fun _ _ _ => rfl
  hrho := fun _ _ _ => rfl
  hc := hc
  hc' := hc'
  hK := fun _ _ _ _ _ => trivial
  hJK := fun _ _ _ => trivial
  hN := fun _ _ _ => Finset.subset_union_right.trans Finset.subset_union_left
  hKJ := fun D a b p _ _ hb heq _ _ => by
    obtain rfl : a = b := heq
    exact hb
  hle := fun n D a b p hD ha _ heq hm _ => by
    obtain rfl : a = b := heq
    rw [Tree.bind_rmap_id, Tree.bind_rmap_id]
    exact (LeRet.rounds_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle n hD ha hm).shows
  hfin := fun D a b p hD ha _ heq hm _ => by
    obtain rfl : a = b := heq
    exact showsFin_dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle hD ha hm

theorem ShowsInfS.proof_lr_dagger_runs {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    ShowsInfS M sem (fun _ => ∅) D (Tree.dagger c a) (Tree.dagger c' a) p := by
  have H := LoopHypRuns.proof_lr_same_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle
  refine ⟨?_, ?_⟩
  · intro E _ D₁ q t T o hD hK _ hF q' hd
    exact divAt_loop_runs H (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD))
      (ha.mono (Finset.coe_subset.2 hD)) rfl (hJ D D₁ hD hm) (hJ D D₁ hD hm) hK hF q' hd
  · intro E _ D₁ q t T o hD hK _ hF hi
    exact infs_loop_runs H (hsd.trans hD) (ha.mono (Finset.coe_subset.2 hD))
      (ha.mono (Finset.coe_subset.2 hD)) rfl (hJ D D₁ hD hm) (hJ D D₁ hD hm) hK hF hi

theorem LeRet.proof_lr_dagger_runs {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  LeRet.dagger_runs_of hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm
    (ShowsInfS.proof_lr_dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm)

end Loop

theorem EquivRet.proof_lr_dagger_runs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      EquivRet M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    EquivRet M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  ⟨LeRet.proof_lr_dagger_runs hW hM hE hI hsem hJ hcs hcs' hc hc'
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).1) hsd ha hm,
    LeRet.proof_lr_dagger_runs hW hM hE hI hsem hJ hcs' hcs hc' hc
      (fun D a p h1 h2 h3 => (hle D a p h1 h2 h3).2) hsd ha hm⟩

end Pool

end SSA
