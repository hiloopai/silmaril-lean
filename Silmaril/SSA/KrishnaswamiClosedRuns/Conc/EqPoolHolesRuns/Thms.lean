module

public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesRuns.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.V4b3f8f5b

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

/-- A valid region is a filling of the region hole, with empty support. -/
theorem validRegRuns_hasRuns (h : (scRuns T).ValidReg L r P) :
    SC.Pool.Fill.HasRuns I.Mt T.sem (regTy L P) ∅ (regFill r) :=
  ⟨regFill_supports r, fun _ γo D p _ hγ hp hm =>
    h γo.1 (p, γo.2) hm D (supp_env_subset hγ) hp⟩

/-- Pointwise equivalence at the precondition gives equivalence of the two region fillings. -/
theorem _root_.SSA.V4b3f8f5b.SC.PoolEqAtRuns.equivR (h : PoolEqAtRuns r r' P) :
    SSA.Pool.Fill.EquivR I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  fun _ γo D p _ hγ hp hm => h γo.1 (p, γo.2) hm D (supp_env_subset hγ) hp

section Holes

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hL : ∀ a, I.mach.LocalAct a)
include hE hI hW1 hnb hL

/-- (P6) Run validity and pointwise equivalence suffice for equality in closing programs. -/
theorem _root_.SSA.V4b3f8f5b.SC.PoolEqAtRuns.ctxEqRuns (hv : (scRuns T).ValidReg L r P)
    (hv' : (scRuns T).ValidReg L r' P) (h : PoolEqAtRuns r r' P) :
    SC.Pool.Fill.CtxEqRuns I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  SC.Pool.Fill.ctxEqR_runs hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) (Model.mt_not_blocked hnb) T.sem_smul (validRegRuns_hasRuns hv)
    (validRegRuns_hasRuns hv') (SC.PoolEqAtRuns.equivR h)

/-- Use the semantic pool equation, which already supplies validity on each side. -/
theorem _root_.SSA.V4b3f8f5b.SC.CEqRegRuns.ctxEqRuns
    (h : CEqRegRuns (EqSemRuns.pool T hE hI hW1 hL) L r r' P) :
    SC.Pool.Fill.CtxEqRuns I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  SC.PoolEqAtRuns.ctxEqRuns hE hI hW1 hnb hL h.left h.right
    fun γ q hq D hD hqD => (h γ q hq D hD hqD).2.2

end Holes

section Order

variable {R : Bool → CRuleD16 → Prop}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (h𝓔 : 𝓔.ActValid) (hnb : ∀ a w, I.mach.step a w ≠ some ∅)
  (hLaw : ∀ b, R b .law → SC.EqSemRuns.SatOrder (EqSemRuns.pool T hE hI hW1 hL) 𝓔 Ax b)
  (hDet : ∀ b, R b .det → SC.EqSemRuns.DetSoundOrder (EqSemRuns.pool T hE hI hW1 hL))
  (hU : ∀ b, R b .fixUnif → (EqSemRuns.pool T hE hI hW1 hL).Unif)
  (hRoT : ∀ b, R b .roInv → Ref.SafeRel.RoInvAtR (scTot T) .tot)
include hSg h𝓔 hnb hLaw hDet hU hRoT

/-- (T3) A derived region equation at either flag gives extended contextual equality
under the enabled-rule hypotheses of simultaneous soundness on runs. -/
theorem CDerOn.ctxEqR_order {b : Bool}
    (h : RunOrder.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqReg b L r r' P)) :
    SC.Pool.Fill.CtxEqRuns I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') := by
  obtain ⟨hv, hv', hp⟩ :=
    CDerOn.eqReg_pool_order hE hI hW1 hL hSg h𝓔 hnb hLaw hDet hU hRoT h
  exact SC.PoolEqAtRuns.ctxEqRuns hE hI hW1 hnb hL hv hv' hp

end Order

end Ref

end SSA.V4b3f8f5b
