module

public import Silmaril.SSA.KrishnaswamiCAS.Conc.EqLawSat.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqLaw.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.JudgSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqLawSat.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- (D11): each law holds of the relation at each part of its type.  If the typings that an
instance of a law has as premises are valid and its two sides are valid, their denotations are
equal at each part of the precondition. -/
def EqSemD16.SatGraded (E : EqSemD16 T) (Es : EffSemD16 I) (𝓔 : Graded.CEffAlg T) (Ax : CAx9BA T) (b : Bool) : Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg}
      {P : CAssnD16 T Γ},
    Graded.CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg9BA L r P → CValidReg9BA L r' P →
    CEqReg9BA E L r r' P

/-- An `E` that satisfies the laws satisfies those that are not laws of threads. -/
theorem EqSemD16.SatGraded.mono {E : EqSemD16 T} {Es : EffSemD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
    (h : E.SatGraded Es 𝓔 Ax true) : E.SatGraded Es 𝓔 Ax false :=
  fun hl => h hl.thr

end Ref

end SSA
