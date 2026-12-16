module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolHoles.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqPoolHoles

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHoles.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

variable {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}

/-- Two valid regions whose pools show the same are `≃` at the type of the hole. -/
theorem PoolEqAtD16.equiv (hv : CValidRegD16 L r P) (hv' : CValidRegD16 L r' P) (h : PoolEqAtD16 r r' P) :
    Pool.Fill.EquivRev I.Mt T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  PoolEqAtD16.proof_equiv hv hv' h

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P6) for regions.**  Two valid regions whose pools show the same at each part of the
precondition, for every environment, are equal by programs with holes. -/
theorem PoolEqAtD16.ctxEq (hv : CValidRegD16 L r P) (hv' : CValidRegD16 L r' P) (h : PoolEqAtD16 r r' P) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  Pool.Fill.ctxEqRev hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
    (ModelD16.mt_noInvent hI hW1) T.sem_smul hv.has hv'.has (PoolEqAtD16.equiv hv hv' h)

/-- An equation that holds of the equality of pools is an equality by programs with holes. -/
theorem CEqRegD16.ctxEq (h : CEqRegD16 (EqSemD16.pool T hE hI hW1 hL) L r r' P) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') := by
  obtain ⟨hv, hv', hp⟩ := (ceqReg_pool_iffD16 hE hI hW1 hL).1 h
  exact PoolEqAtD16.ctxEq hE hI hW1 hL hv hv' hp

end Ref

end SSA
