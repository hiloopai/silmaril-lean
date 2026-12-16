module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolBridgeInf.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolBridgeFin.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolBridgeInf.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- **(P7) for the infinite runs holds.** -/
theorem poolBridgeTInf (T : ThrModel I.toInterpretation 𝒩) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeTInf T :=
  fun h => h.showsInfS hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul

/-- **(P7) holds**: thread trees that are equal at a type make pools that show the same. -/
theorem poolBridgeT (T : ThrModel I.toInterpretation 𝒩) (hL : ∀ a, I.mach.LocalAct a)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W) :
    PoolBridgeT T :=
  fun h => h.equivS hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul monotone_const monotone_const

end Ref

end SSA.Designated
