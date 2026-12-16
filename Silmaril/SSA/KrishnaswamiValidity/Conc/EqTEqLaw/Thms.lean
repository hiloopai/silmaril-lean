module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqPoolGoals.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.EqTEqLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqLaw.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  {𝓔 : Graded.CEffAlg T}

/-- **The laws that are not laws of threads, for equality at a type.**  For each instance of such
a law whose two sides are valid, the two sides are equal at the type at each part of the
precondition. -/
theorem Graded.teqAt_of_law {Ax : CAx9BA T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)
    {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (hl : Graded.CLaw 𝓔 Ax (fun j => j.Valid (EffSemD16.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P) : TEqAt9BA L s s' P :=
  Graded.proof_teqAt_of_law hE hI hW1 hL hAx hl hv hv'

/-- **Equality at a type satisfies the laws that are not laws of threads**, given an assumption on
the axioms: (D11) at the flag `false`, for the instance `EqSem.ofTEq`. -/
theorem Graded.sat_ofTEq_inner {Ax : CAx9BA T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P) :
    (EqSemD16.ofTEq T hE hI hW1).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false :=
  fun hl hv hv' => (ceqReg_ofTEq_iff_teqAt9BA hE hI hW1).2
    (Graded.teqAt_of_law hE hI hW1 hL hAx hl hv hv')

end Laws

end Ref

end SSA
