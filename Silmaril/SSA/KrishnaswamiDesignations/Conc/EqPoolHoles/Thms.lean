module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHoles.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqPoolHoles

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHoles.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- Two valid regions whose pools show the same are `≃` at the type of the hole. -/
theorem _root_.SSA.Designated.SC.PoolEqAt.equiv (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAt r r' P) :
    Pool.Fill.EquivRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  _root_.SSA.Designated.SC.PoolEqAt.proof_equiv hv hv' h

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P6) for regions.**  Two valid regions whose pools show the same at each part of the
precondition, for every environment, are equal by programs with holes. -/
theorem _root_.SSA.Designated.SC.PoolEqAt.ctxEq (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAt r r' P) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Pool.Fill.ctxEqRev hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hv.has hv'.has (PoolEqAt.equiv hv hv' h)

/-- An equation that holds of the equality of pools is an equality by programs with holes. -/
theorem _root_.SSA.Designated.SC.CEqReg.ctxEq (h : CEqReg (EqSem.pool T hE hI hW1 hL) L r r' P) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := (ceqReg_pool_iff hE hI hW1 hL).1 h
  exact PoolEqAt.ctxEq hE hI hW1 hL hv hv' hp

end Ref

end SSA.Designated
