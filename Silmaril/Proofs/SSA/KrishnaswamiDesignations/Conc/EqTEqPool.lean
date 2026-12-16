module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqPool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolBridgeInf.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqPool.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l}
  {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem _root_.SSA.Designated.SC.TEqMono.proof_poolRel {X : Type} [Nominal 𝔸 X]
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W T.Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W T.Fml)} {D : Finset 𝔸} {c c' : T.Tr X}
    {p : Part 𝔸 W T.Fml} (h : TEqMono T Q Sp D c c' p) : PoolRel T Q Sp D c c' p :=
  ⟨h.safe, h.symm.safe,
    h.2.2.equivS hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1)
      T.sem_smul h.1 h.2.1⟩

theorem CEqJ.proof_holds_pool_of_teq {j : CEqJ T} (h : j.Holds (EqSem.ofTEq T hE hI hW1)) :
    j.Holds (EqSem.pool T hE hI hW1 hL) := by
  cases j with
  | reg L r r' P =>
    exact fun γ q hq D hD hqD => TEqMono.proof_poolRel hE hI hW1 hL (h γ q hq D hD hqD)
  | lab L t t' M =>
    exact fun γ e q hq D hD hqD => TEqMono.proof_poolRel hE hI hW1 hL (h γ e q hq D hD hqD)

end Ref

end SSA.Designated
