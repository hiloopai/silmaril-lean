module

public import Silmaril.SSA.KrishnaswamiPoolLawsR.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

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
theorem proof_sat_eqPool_ra : (eqPool (T := T) R).SatRun (effStd R) 𝓔 Ax true :=
  sat_ofPool_of_thr (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R)
    (fun h hv hv' => (hAx h hv hv').poolEqAt (mach_equivariant_of_over R)
      (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R))
    (poolThreadLaws (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
      (mach_localAct_of_over R) _ 𝓔)

omit [Nonempty T.Fml] hSg in
theorem proof_sat_eqPoolR_ra (hnb : ∀ a w, I.mach.step a w ≠ some ∅) :
    (eqPoolR (T := T) R).SatRun (effStd R) 𝓔 Ax true :=
  sat_ofPoolR (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1 hnb
    (mach_localAct_of_over R)
    (fun h hv hv' => (hAx h hv hv').poolEqAtR (mach_equivariant_of_over R)
      (mach_noInvent_of_over R) R.sc_w1 hnb (mach_localAct_of_over R))
    (poolThreadLawsR (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
      (mach_localAct_of_over R) hnb _ 𝓔)

end Eq

end Ref

end SSA.RunOrder
