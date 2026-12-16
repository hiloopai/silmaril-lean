module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqCong.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqEff.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Sound.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {𝓔 : CEffAlg T}

/-- The meaning of a judgement.  `E b` is the equality of thread trees for the equations with the
flag `b`. -/
def CJudg.Sem (E : Bool → EqSem T) (Es : EffSem I) : CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqReg (E b) L r r' P
  | .eqLab b L t t' M => CEqLab (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.Valid Es
  | j@(.lab _ _ _ _) => j.Valid Es

/-- Two equalities of thread trees, one for each flag. -/
def _root_.SSA.Interpreted.SC.EqSem.pick (E₀ E₁ : EqSem T) : Bool → EqSem T
  | false => E₀
  | true => E₁

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- The meaning of a judgement in a moded safety relation (notes/concurrent/safety.md 3.2).  A
typing is valid in the relation of its mode, and has the predicates of its effect.  An equation
holds of the equality of thread trees, if what is valid in the relation is valid in SC. -/
def CJudg.SemIn (𝒮 : Safety.Moded T Sg) (E : Bool → EqSem T) (Es : EffSem I) :
    CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => 𝒮.ToSC 𝓔 → CEqReg (E b) L r r' P
  | .eqLab b L t t' M => 𝒮.ToSC 𝓔 → CEqLab (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.SafeIn 𝒮 ∧ j.Eff Es
  | j@(.lab _ _ _ _) => j.SafeIn 𝒮 ∧ j.Eff Es

end Ref

end SSA.Interpreted
