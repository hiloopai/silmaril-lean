module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqLawSat.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EqLaw.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.EqSem.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.JudgSem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqLawSat.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

namespace SSA.Guarded

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}

/-- (D11): each law holds of the relation at each part of its type.  If the typings that an
instance of a law has as premises are valid and its two sides are valid, their denotations are
equal at each part of the precondition. -/
def _root_.SSA.Guarded.SC.EqSem.Sat (E : EqSem T) (Es : EffSem I) (𝓔 : CEffAlg T) (Ax : CAx T) (b : Bool) :
    Prop :=
  ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
      {P : CAssn T Γ},
    CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg L r P → CValidReg L r' P →
    CEqReg E L r r' P

/-- An `E` that satisfies the laws satisfies those that are not laws of threads. -/
theorem _root_.SSA.Guarded.SC.EqSem.Sat.mono {E : EqSem T} {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}
    (h : E.Sat Es 𝓔 Ax true) : E.Sat Es 𝓔 Ax false :=
  fun hl => h hl.thr

end Ref

end SSA.Guarded
