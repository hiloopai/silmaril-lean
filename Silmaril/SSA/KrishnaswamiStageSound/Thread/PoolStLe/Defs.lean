module

public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolShows.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStLe.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **Where the state `u` is stuck, the state `v` is**, up to a renaming that fixes the names `G`. -/
def StLe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸)
    (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  ∀ q', StuckAt M sem E u.1 u.2.1 u.2.2 q' →
    ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧ StuckAt M sem E v.1 v.2.1 v.2.2 (π • q')

end Pool

end SSA
