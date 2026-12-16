module

public import Silmaril.SSA.KrishnaswamiStageOps.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.EqPoolHolesR.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

/-! ## (RA-E) -/

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- The equality of pools on runs of a model with an RA machine over its machine of threads. -/
noncomputable abbrev eqPoolR : EqSem T :=
  EqSem.poolR T (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R)

/-- An equation that holds of the equality of pools on runs is an equality by programs with holes
on the RA machine: it holds of the order of four clauses (`ceqReg_pool_of_poolR`). -/
theorem _root_.SSA.Designated.SC.CEqReg.ctxEq_raR (h : CEqReg (eqPoolR (T := T) R) L r r' P) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq_ra R (ceqReg_pool_of_poolR _ _ _ _ h)

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hSg hAx

/-- **(RA-E), with the laws of threads, from the equality on runs.**  An equation of regions
derived with the rules `Rl` at the flag `true` is an equality by programs with holes on the RA
machine, if the equality of pools on runs satisfies the laws, where `Rl true` has the rule `law`,
and has what the rules `det` and `fix-unif` ask, where `Rl true` has them.  As
`_root_.SSA.Lockset.Ref.CDerOn.ctxEq_thr_ra`, with `det` and `fix-unif` asked of the equality on runs. -/
theorem _root_.SSA.Lockset.Ref.CDerOn.ctxEq_thr_raR_of_sat (h𝓔 : 𝓔.ActValid) {Rl : Bool → CRuleD16 → Prop}
    (hLaw : Rl true .law → (eqPoolR (T := T) R).Sat (effStd R) 𝓔 Ax true)
    (hDet : Rl true .det → (eqPoolR (T := T) R).DetSound (effStd R))
    (hU : Rl true .fixUnif → (eqPoolR (T := T) R).Unif)
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax Rl (.eqReg true L r r' P)) :
    R.CtxEq T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  RAV.Over.ctxEq_iff.2 (_root_.SSA.Lockset.Ref.CDerOn.ctxEq_thrR _ _ _ _ hSg h𝓔 hAx hLaw hDet hU h)

end Eq

end Ref

end SSA.Designated
