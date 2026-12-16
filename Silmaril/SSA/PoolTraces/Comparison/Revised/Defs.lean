module

public import Silmaril.SSA.PoolTraces.Comparison.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoop.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms

/-! The same hypotheses with revised body safety.

Adapted from **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/Thread/PoolUnif.lean` at
`80af2fe13a635dcfe2aaed09ec869b06abf3b19f`,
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

structure UnifHypRev (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)) (J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml))
    (sd : Finset 𝔸) (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A))
    (c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')) (τ : A → A') : Prop where
  hW : NomSepAlg.W1 𝔸 W
  hM : ∀ a, M.PersAct a
  hE : M.Equivariant
  hI : M.NoInvent
  hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ)
  hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂
  hJ' : ∀ D₁ D₂, D₁ ⊆ D₂ → J' D₁ ⊆ J' D₂
  hcs : FunSupports (↑sd : Set 𝔸) c
  hcs' : FunSupports (↑sd : Set 𝔸) c'
  hτs : FunSupports (↑sd : Set 𝔸) τ
  hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p
  hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A') → (a, p) ∈ J' D →
    M.SafeDRev sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (c' a) p
  hτJ : ∀ D a p, (a, p) ∈ J D → (τ a, p) ∈ J' D

end Pool

end SSA
