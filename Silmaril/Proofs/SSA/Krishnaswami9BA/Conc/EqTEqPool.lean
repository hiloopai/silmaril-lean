module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqPool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqPool.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {P : CAssnD16 T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem CEqJ9BA.proof_holds_pool_of_teq {j : CEqJ9BA T} (h : j.Holds (EqSemD16.ofTEq T hE hI hW1)) :
    j.Holds (EqSemD16.pool T hE hI hW1 hL) := by
  cases j with
  | reg L r r' P =>
    exact fun γ q hq D hD hqD => TEqMonoD16.poolRel hE hI hW1 hL (h γ q hq D hD hqD)
  | lab L t t' M =>
    exact fun γ e q hq D hD hqD => TEqMonoD16.poolRel hE hI hW1 hL (h γ e q hq D hD hqD)

end Ref

end SSA
