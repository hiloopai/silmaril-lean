module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqLawSat.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.JudgSem.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.AssnLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqLawSat.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- (D11): each law holds of the relation at each part of its type.  If the typings that an
instance of a law has as premises are valid and its two sides are valid, their denotations are
equal at each part of the precondition. -/
def _root_.SSA.Designated.SC.EqSem.SatRun (E : EqSem T) (Es : EffSem I) (𝓔 : CEffAlg T) (Ax : CAx T) (b : Bool) :
    Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ},
    CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg L r P → CValidReg L r' P →
    CEqReg E L r r' P

/-- An `E` that satisfies the laws satisfies those that are not laws of threads. -/
theorem _root_.SSA.Designated.SC.EqSem.SatRun.mono {E : EqSem T} {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}
    (h : E.SatRun Es 𝓔 Ax true) : E.SatRun Es 𝓔 Ax false :=
  fun hl => h hl.thr

end Ref

end SSA.RunOrder
