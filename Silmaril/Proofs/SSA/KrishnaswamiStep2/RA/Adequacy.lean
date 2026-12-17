module

public import Silmaril.SSA.KrishnaswamiErasure.RA.Cons.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolHolesT3.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.EqPoolThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hSg hAx

omit [Nonempty T.Fml] hSg in
theorem proof_sat_eqPoolS_ra : SC.EqSem.Sat (Designated.Ref.eqPool (T := T) R) (effStd R) 𝓔 Ax true :=
  sat_ofPoolS_of_thr (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R)
    (fun h hv hv' => (hAx h hv hv').poolEqAt (mach_equivariant_of_over R)
      (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R))
    (poolThreadLawsS (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
      (mach_localAct_of_over R) _ 𝓔)

omit [Nonempty T.Fml] hSg in
theorem proof_sat_eqPool_ra (hnb : ∀ a w, I.mach.step a w ≠ some ∅) :
    SC.EqSem.Sat (Designated.Ref.eqPoolR (T := T) R) (effStd R) 𝓔 Ax true :=
  sat_ofPool (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1 hnb
    (mach_localAct_of_over R)
    (fun h hv hv' => (hAx h hv hv').poolEqAtR (mach_equivariant_of_over R)
      (mach_noInvent_of_over R) R.sc_w1 hnb (mach_localAct_of_over R))
    (poolThreadLaws (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
      (mach_localAct_of_over R) hnb _ 𝓔)

end Eq

end Ref

end SSA.Vff77e904
