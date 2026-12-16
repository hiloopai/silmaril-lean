module

public import Silmaril.SSA.Refinement.PoolSwitch.RA.Defs
import Silmaril.Proofs.SSA.Refinement.PoolSwitch.RA

/-!
# RA contexts from the run comparison

Independent adapters for Neel Krishnaswami's §4.14(c). The conclusion
is the existing RA observation `out`. No RA blocking observation is added.
-/

public section

namespace SSA.Designated.Ref.PoolSwitch

open _root_.SSA.Designated.SC Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig}
  {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W Mem : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} (R : SSA.RAV.Over I.Mt Mem)

variable {𝓔 : CEffAlg T} {Ax : CAx T}
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx in
/-- Under (I0) the swap law is exactly the remaining condition for the old table. -/
theorem sat_eqPoolR_ra_iff (hnb : ∀ a w, I.mach.step a w ≠ some ∅) :
    (eqPoolR (T := T) R).Sat (effStd R) 𝓔 Ax true ↔ ValidSwaps T :=
  Proofs.sat_eqPoolR_ra_iff R @hAx hnb

variable [Nonempty T.Fml] {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {Sg : Specs I.toInterpretation}
  {Rl : Bool → CRuleD16 → Prop}

/-- Forget the fifth comparison, then use the existing RA contextual theorem. -/
theorem ctxEq_raR (h : CEqReg (eqPoolR (T := T) R) L r r' P) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq_ra R (ceqReg_pool_of_poolR _ _ _ _ h)

include hAx in
/-- Each closure premise is on the run relation and only for an enabled rule. -/
theorem ctxEq_thr_raR (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
    (hLaw : Rl true .law → (eqPoolR (T := T) R).Sat (effStd R) 𝓔 Ax true)
    (hDet : Rl true .det → (eqPoolR (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (eqPoolR (T := T) R).Unif)
    (h : SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  ctxEq_raR R (SSA.Lockset.Ref.CDerOn.eq_sound_poolR_thr _ _ _ _ hSg h𝓔 @hAx
    hLaw hDet hU (j := .reg L r r' P) h)

end SSA.Designated.Ref.PoolSwitch
