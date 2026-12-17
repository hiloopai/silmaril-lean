module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqLawSat.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqTEqLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqLaw.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  {𝓔 : CEffAlg T}

/-- **The laws that are not laws of threads, for equality at a type.**  For each instance of such
a law whose two sides are valid, the two sides are equal at the type at each part of the
precondition. -/
theorem teqAt_of_law {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hl : CLaw 𝓔 Ax (fun j => j.ValidSeg (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : TEqAt L s s' P :=
  proof_teqAt_of_law hE hI hW1 hL hAx hl hv hv'

/-- **Equality at a type satisfies the laws that are not laws of threads**, given an assumption on
the axioms: (D11) at the flag `false`, for the instance `EqSem.ofTEq`. -/
theorem sat_ofTEq_inner {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P) :
    SC.EqSem.Sat (EqSem.ofTEq T hE hI hW1) (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  fun hl hv hv' => (ceqReg_ofTEq_iff_teqAt hE hI hW1).2
    (teqAt_of_law hE hI hW1 hL hAx hl hv hv')

end Laws

end Ref

end SSA.Vff77e904
