module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Thread.PoolUnifR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifRuns.lean
   Revision e71045f52a7cb656dc32970dc2fde64ac5a110ec. See docs/ssa/ssa-v2/comparisons/krishnaswami-unif-runs.md. -/

/-! The unchanged lemma `stuck_botCut` moved here in the source.
Its proof is shared with the previous release. -/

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

/-- **The hypotheses of uniformity, with the bodies valid on runs**, but the premise.  They are those
of `UnifHypRev` (`PoolUnif.lean`) with `ValidRuns` for `M.SafeD`: `J` is an invariant of the loop `c` at
`A`, and `J'` of the loop `c'` at `A'`; each body is valid on runs from each part of its invariant, for
the invariant again where it does not exit.  `τ` takes the parts of `J` to parts of `J'`. -/
structure UnifHypR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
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
  /-- `c` is valid on runs -/
  hc : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
    ValidRuns M sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p
  /-- `c'` is valid on runs -/
  hc' : ∀ D a p, sd ⊆ D →
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A') → (a, p) ∈ J' D →
    ValidRuns M sem (fun D => sumPost Set.univ (J' D)) (fun _ => ∅) D (c' a) p
  hτJ : ∀ D a p, (a, p) ∈ J D → (τ a, p) ∈ J' D

end Pool

end SSA

namespace SSA.SC.Pool

export _root_.SSA.Pool (stuck_botCut UnifHypR)

namespace UnifHypR
export _root_.SSA.Pool.UnifHypR (mk rec hW hM hE hI hsem hJ hJ' hcs hcs' hτs hc hc' hτJ)
end UnifHypR

end SSA.SC.Pool
