module

public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Rank.Thms
public import Silmaril.SSA.KrishnaswamiTotalRuns.Run.SysSteps.Thms

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Thread/PoolTotFin.lean
   Revision 2a6dc9b04c26ee5d743c6330178da0673a4bf605. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

section Def

variable (M sem)

/-- Krishnaswami's infinite-step or bottom test at a named pool and observer state. -/
def StepsInfAt (E : Env 𝔸 W Fml X) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (q : E.Q) : Prop :=
  (sys M sem E).StepsInf (D, σ, q)

end Def

end Pool

end SSA

namespace SSA.SC.Pool
export _root_.SSA.Pool (StepsInfAt)
end SSA.SC.Pool
