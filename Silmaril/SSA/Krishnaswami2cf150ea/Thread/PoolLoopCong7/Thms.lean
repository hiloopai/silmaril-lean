module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPool.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms

/-!
Neel Krishnaswami, *ssa-v2* at 2cf150ea, SC/Thread/PoolLoopCong7.
Specialize his four-clause law test to the loop congruence of the model.
This statement uses the effect algebra with whole-share acquisition.
-/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

/-- Law satisfaction at the segment reading requires agreement of four observations
for each law instance with valid endpoints. -/
theorem sat_poolS_iff {Es : EffSem I} {𝓔 : Vff77e904.Ref.CEffAlg T} {Ax : CAx T} {b : Bool} :
    Vff77e904.SC.EqSem.Sat (PoolOrders.SC.EqSem.poolS T hE hI hW1 hL) Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
          {P : CAssn T Γ},
        Vff77e904.Ref.CLaw 𝓔 Ax (fun j => j.ValidSeg Es) b L r r' P →
        CValidReg L r P → CValidReg L r' P → Designated.SC.PoolEqAt r r' P :=
  Vff77e904.Ref.sat_ofPoolS_iff hE hI hW1 hL (poolDaggerLe T hE hI hW1 hL)

end SSA.V2cf150ea.Ref
