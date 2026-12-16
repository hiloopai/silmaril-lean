module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolHolesAdequacy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqPoolHoles

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHoles.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

variable {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}

/-- A valid region has the type of the hole. -/
theorem CValidRegRev.has (h : CValidRegRev L r P) :
    Pool.Fill.HasRev I.Mt T.sem (regTy L P) ∅ (regFill r) :=
  ⟨regFill_supports r, fun _ γo D p _ hγ hp hm =>
    h γo.1 (p, γo.2) hm D (supp_env_subset hγ) hp⟩

/-- Two valid regions whose pools show the same are `≃` at the type of the hole. -/
theorem PoolEqAt.equivRev (hv : CValidRegRev L r P) (hv' : CValidRegRev L r' P) (h : PoolEqAt r r' P) :
    Pool.Fill.EquivRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  PoolEqAt.proof_equivRev hv hv' h

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **(P6) for regions.**  Two valid regions whose pools show the same at each part of the
precondition, for every environment, are equal by programs with holes. -/
theorem PoolEqAt.ctxEqRev (hv : CValidRegRev L r P) (hv' : CValidRegRev L r' P) (h : PoolEqAt r r' P) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  Pool.Fill.ctxEqRev hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hv.has hv'.has (PoolEqAt.equivRev hv hv' h)

/-- An equation that holds of the equality of pools is an equality by programs with holes. -/
theorem CEqRegRev.ctxEq (h : CEqRegRev (EqSemRev.pool T hE hI hW1 hL) L r r' P) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ := (ceqReg_pool_iffRev hE hI hW1 hL).1 h
  exact PoolEqAt.ctxEqRev hE hI hW1 hL hv hv' hp

end Ref

end SSA
