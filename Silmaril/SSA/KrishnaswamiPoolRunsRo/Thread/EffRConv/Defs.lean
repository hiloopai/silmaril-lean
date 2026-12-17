module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong3.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/EffRConv.lean
   Revision af4f7fae8de3cde1d5b65c66a659fa9fb9e8be50. See NOTICES/KrishnaswamiSSA/README.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- Keep the same states and parts and disable all environment moves. -/
def Env.noMv (E : Env 𝔸 W Fml X) : Env 𝔸 W Fml X where
  Q := E.Q
  part := E.part
  move := fun _ _ _ _ _ _ => False

instance Env.noMv.instMulAction (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) E.noMv.Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) E.Q)

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem Env.noMv_no_move (E : Env 𝔸 W Fml X) (q : E.noMv.Q) (B N : Finset 𝔸)
    (l : MvLbl 𝔸 W Fml X) (acc : Bool) (q' : E.noMv.Q) : ¬ E.noMv.move q B N l acc q' :=
  fun h => h

end Pool
end SSA

namespace SSA.SC.Pool.Env
export _root_.SSA.Pool.Env (noMv noMv_no_move)
end SSA.SC.Pool.Env

namespace SSA.SC.Pool.Env.noMv
export _root_.SSA.Pool.Env.noMv (instMulAction)
end SSA.SC.Pool.Env.noMv
