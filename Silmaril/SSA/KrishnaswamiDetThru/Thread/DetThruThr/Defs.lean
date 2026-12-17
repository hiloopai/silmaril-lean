module

public import Silmaril.SSA.KrishnaswamiDetThru.Thread.DetThru.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/DetThruThr.lean
   Revision 54a6cc9d1e617a33fcd017ce324b6fc3eac4483d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.V54a6cc9d

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

open _root_.SSA.Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- The residual is fault-free and every exit fresh for D lifts to an exit of the base tree. -/
def Along (M : Machine 𝔸 S W) (D : Finset 𝔸) (c₀ : Tree S.R X) (h₀ : W) (c : Tree S.R X)
    (h : W) : Prop :=
  ¬ M.Faults c h ∧ ∀ B x h', M.Exits c h B x h' → Disjoint B D →
    ∃ B', M.Exits c₀ h₀ B' x h' ∧ Disjoint B' D

end Machine

end SSA.V54a6cc9d
