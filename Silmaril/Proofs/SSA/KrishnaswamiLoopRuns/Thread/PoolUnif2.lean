module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolUnif2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnif2.lean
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
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {sd : Finset 𝔸} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

theorem UnifHypRev.proof_lr_loopHyp_rev_runs (H : UnifHypRev M sem J J' sd c c' τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c' (τ a)) (Tree.bind (c a) (Tree.rmap τ)) p) :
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
  hc := fun D a p h1 h2 h3 =>
    (H.hc' D a p h1 h2 h3).validRuns (sumPost_mono H.hJ') (fun _ _ _ => subset_rfl)
  hc' := fun D a p h1 h2 h3 =>
    (H.hc D a p h1 h2 h3).validRuns (sumPost_mono H.hJ) (fun _ _ _ => subset_rfl)
  hK := fun _ _ _ _ _ => trivial
  hJK := fun _ _ _ => trivial
  hN := fun _ _ _ => Finset.subset_union_right.trans Finset.subset_union_left
  hKJ := fun D a b p _ _ hb heq _ _ => by
    obtain rfl : a = τ b := heq
    exact H.hτJ D b p hb
  hle := fun n D a b p hD _ hb heq _ hmR => by
    obtain rfl : a = τ b := heq
    rw [Tree.bind_rmap_id]
    exact (LeRev.rounds_unif' H hle n hD hb hmR).shows
  hfin := fun D a b p hD _ hb heq _ hmR => by
    obtain rfl : a = τ b := heq
    exact showsFin_unifRev' H hle hD hb hmR

section Names

variable {J₀ : Set (A × Part 𝔸 W Fml)}

theorem UnifHypRev.proof_lr_loopHyp_runs (H : UnifHypRev M sem (Machine.namesPost J₀) J' sd c c' τ)
    (hJ₀ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ a p, (a, p) ∈ J₀ → (π • a, π • p) ∈ J₀)
    (hN : KeepsNames sd J₀ τ)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) →
      (a, p) ∈ Machine.namesPost J₀ D →
      LeRev M sem D (Tree.bind (c a) (Tree.rmap τ)) (c' (τ a)) p) :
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
  hc := fun D a p h1 h2 h3 =>
    (H.hc D a p h1 h2 h3).validRuns (sumPost_mono H.hJ) (fun _ _ _ => subset_rfl)
  hc' := fun D a p h1 h2 h3 =>
    (H.hc' D a p h1 h2 h3).validRuns (sumPost_mono H.hJ') (fun _ _ _ => subset_rfl)
  hK := hJ₀
  hJK := fun _ _ he => he.1
  hN := hN
  hKJ := fun _ _ _ _ _ hK _ _ _ hp => ⟨hK, hp⟩
  hle := fun n D a b p hD ha _ heq hmL _ => by
    obtain rfl : τ a = b := heq
    rw [Tree.bind_rmap_id]
    exact (LeRev.rounds_unif H hle n hD ha hmL).shows
  hfin := fun D a b p hD ha _ heq hmL _ => by
    obtain rfl : τ a = b := heq
    exact showsFin_unifRev H hle hD ha hmL

end Names

end Pool

end SSA
