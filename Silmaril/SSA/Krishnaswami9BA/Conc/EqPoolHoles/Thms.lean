module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolHoles.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqPoolHoles

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHoles.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

/-- Two valid regions whose pools show the same are `≃` at the type of the hole. -/
theorem PoolEqAt9BA.equiv (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P) (h : PoolEqAt9BA r r' P) :
    Pool.Fill.EquivRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  PoolEqAt9BA.proof_equiv hv hv' h

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P6) for regions.**  Two valid regions whose pools show the same at each part of the
precondition, for every environment, are equal by programs with holes. -/
theorem PoolEqAt9BA.ctxEq (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P) (h : PoolEqAt9BA r r' P) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  Pool.Fill.ctxEqRev hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
    (ModelD16.mt_noInvent hI hW1) T.sem_smul hv.has hv'.has (PoolEqAt9BA.equiv hv hv' h)

/-- An equation that holds of the equality of pools is an equality by programs with holes. -/
theorem CEqReg9BA.ctxEq (h : CEqReg9BA (EqSemD16.pool T hE hI hW1 hL) L r r' P) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') := by
  obtain ⟨hv, hv', hp⟩ := (ceqReg_pool_iff9BA hE hI hW1 hL).1 h
  exact PoolEqAt9BA.ctxEq hE hI hW1 hL hv hv' hp

end Ref

end SSA
