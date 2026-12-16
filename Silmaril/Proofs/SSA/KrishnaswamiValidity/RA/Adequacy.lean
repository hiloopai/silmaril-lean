module

public import Silmaril.SSA.Krishnaswami9BA.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiValidity.RA.Typed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.EqPoolThr.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Adequacy.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

section Eq

variable [Nonempty T.Fml] {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
  {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

variable {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hSg hAx

omit [Nonempty T.Fml] hSg in
theorem Graded.proof_sat_eqPool_ra : (eqPool (T := T) R).SatGraded (effStd R) 𝓔 Ax true :=
  Graded.sat_ofPool_of_thr (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
    (mach_localAct_of_over R)
    (fun h hv hv' => (hAx h hv hv').poolEqAt (mach_equivariant_of_over R)
      (mach_noInvent_of_over R) R.sc_w1 (mach_localAct_of_over R))
    (Graded.poolThreadLaws (mach_equivariant_of_over R) (mach_noInvent_of_over R) R.sc_w1
      (mach_localAct_of_over R) _ 𝓔)

end Eq

end Ref

end SSA
