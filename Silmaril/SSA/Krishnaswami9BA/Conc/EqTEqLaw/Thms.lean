module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqAt.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqLaw.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqTEqLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqLaw.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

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
  {𝓔 : CEffAlg9BA T}

/-- An equation holds of the instance for equality at a type if and only if its two sides are
equal at the type, at each part of the precondition. -/
theorem ceqReg_ofTEq_iff_teqAt9BA {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ} :
    CEqReg9BA (EqSemD16.ofTEq T hE hI hW1) L r r' P ↔ TEqAt9BA L r r' P :=
  ceqReg_ofTEq_iff9BA hE hI hW1

/-- **The laws that are not laws of threads, for equality at a type.**  For each instance of such
a law whose two sides are valid, the two sides are equal at the type at each part of the
precondition. -/
theorem teqAt_of_law9BA {Ax : CAx9BA T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)
    {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (hl : CLaw9BA 𝓔 Ax (fun j => j.Valid (EffSemD16.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidReg9BA L s P) (hv' : CValidReg9BA L s' P) : TEqAt9BA L s s' P :=
  proof_teqAt_of_law9BA hE hI hW1 hL hAx hl hv hv'

/-- **Equality at a type satisfies the laws that are not laws of threads**, given an assumption on
the axioms: (D11) at the flag `false`, for the instance `EqSem.ofTEq`. -/
theorem sat_ofTEq_inner9BA {Ax : CAx9BA T}
    (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P) :
    (EqSemD16.ofTEq T hE hI hW1).Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false :=
  fun hl hv hv' => (ceqReg_ofTEq_iff_teqAt9BA hE hI hW1).2
    (teqAt_of_law9BA hE hI hW1 hL hAx hl hv hv')

end Laws

end Ref

end SSA
