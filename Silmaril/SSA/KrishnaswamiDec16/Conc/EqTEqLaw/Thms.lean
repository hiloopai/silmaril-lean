module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqAt.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqLaw.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqTEqLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqLaw.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  {𝓔 : CEffAlgD16 T}

/-- An equation holds of the instance for equality at a type if and only if its two sides are
equal at the type, at each part of the precondition. -/
theorem ceqReg_ofTEq_iff_teqAtD16 {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ} :
    CEqRegD16 (EqSemD16.ofTEq T hE hI hW1) L r r' P ↔ TEqAtD16 L r r' P :=
  ceqReg_ofTEq_iffD16 hE hI hW1

/-- **The laws that are not laws of threads, for equality at a type.**  For each instance of such
a law whose two sides are valid, the two sides are equal at the type at each part of the
precondition. -/
theorem teqAt_of_lawD16 {Ax : CAxD16 T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → TEqAtD16 L s s' P)
    {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (hl : CLawD16 𝓔 Ax (fun j => j.Valid (EffSemD16.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidRegD16 L s P) (hv' : CValidRegD16 L s' P) : TEqAtD16 L s s' P :=
  proof_teqAt_of_lawD16 hE hI hW1 hL hAx hl hv hv'

/-- **Equality at a type satisfies the laws that are not laws of threads**, given an assumption on
the axioms: (D11) at the flag `false`, for the instance `EqSem.ofTEq`. -/
theorem sat_ofTEq_innerD16 {Ax : CAxD16 T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTmD16 T Γ l .reg}
      {P : CAssnD16 T Γ}, Ax L s s' P → CValidRegD16 L s P → CValidRegD16 L s' P → TEqAtD16 L s s' P) :
    (EqSemD16.ofTEq T hE hI hW1).Sat (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false :=
  fun hl hv hv' => (ceqReg_ofTEq_iff_teqAtD16 hE hI hW1).2
    (teqAt_of_lawD16 hE hI hW1 hL hAx hl hv hv')

end Laws

end Ref

end SSA
