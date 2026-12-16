module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLocalFirst.Thms

/-! # Running a local prefix first, with joint deadlock

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §§4.3, 4.12 (O1–O3),
`865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
This extension of `Pool.RunsFirst` uses the released pool transitions. -/

@[expose] public section

namespace SSA.Refinement.Reorder

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

/-- Reorder every observation, including a run to a dead endpoint. In the latter
case the configuration and observer state are exact. Only knowledge may differ. -/
structure First (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Pool.Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q]
    (s : 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q : E.Q)
    {Y : Type u} (c : Tree (thrSigF 𝔸 Fml S).R Y)
    (k : Y → Tree (thrSigF 𝔸 Fml S).R X) : Prop where
  runs : RunsFirst M sem E s D σ q c k
  dead : ∀ {K τ q'}, (sys M sem E).Reach (D, σ, q) (K, τ, q') →
    (sys M sem E).Dead (K, τ, q') → ∃ D₁ y p' K',
      TRun M sem E s k c (D, σ, q) y (D₁, σ.setThr s (k y) p', q) ∧
      (sys M sem E).Reach (D₁, σ.setThr s (k y) p', q) (K', τ, q') ∧
      (sys M sem E).Dead (K', τ, q')

end SSA.Refinement.Reorder
