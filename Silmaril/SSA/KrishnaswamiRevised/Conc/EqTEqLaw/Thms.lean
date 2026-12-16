module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqLaw.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqAt.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqLaw.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.EqTEqLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqLaw.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  {𝓔 : CEffAlgRev T}

/-- An equation holds of the instance for equality at a type if and only if its two sides are
equal at the type, at each part of the precondition. -/
theorem ceqReg_ofTEq_iff_teqAtRev {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ} :
    CEqRegRev (EqSemRev.ofTEq T hE hI hW1) L r r' P ↔ TEqAtRev L r r' P :=
  ceqReg_ofTEq_iffRev hE hI hW1

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

/-- **The laws that are not laws of threads, for equality at a type.**  For each instance of such
a law whose two sides are valid, the two sides are equal at the type at each part of the
precondition. -/
theorem teqAt_of_lawRev {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidRegRev L s P → CValidRegRev L s' P → TEqAtRev L s s' P)
    {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg} {P : CAssn T Γ}
    (hl : CLawRev 𝓔 Ax (fun j => j.Valid (EffSem.std hE hI hW1 hL)) false L s s' P)
    (hv : CValidRegRev L s P) (hv' : CValidRegRev L s' P) : TEqAtRev L s s' P :=
  proof_teqAt_of_lawRev hE hI hW1 hL hW2 hAx hl hv hv'

/-- **Equality at a type satisfies the laws that are not laws of threads**, given an assumption on
the axioms: (D11) at the flag `false`, for the instance `EqSem.ofTEq`. -/
theorem sat_ofTEq_innerRev {Ax : CAx T}
    (hAx : ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ l .reg}
      {P : CAssn T Γ}, Ax L s s' P → CValidRegRev L s P → CValidRegRev L s' P → TEqAtRev L s s' P) :
    (EqSemRev.ofTEq T hE hI hW1).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false :=
  fun hl hv hv' => (ceqReg_ofTEq_iff_teqAtRev hE hI hW1).2
    (teqAt_of_lawRev hE hI hW1 hL hW2 hAx hl hv hv')

end Laws

end Ref

end SSA
