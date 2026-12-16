module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Sound.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T}

/-- The meaning of a judgement.  `E b` is the equality of thread trees for the equations with the
flag `b`. -/
def Graded.CJudg.Sem (E : Bool → EqSemD16 T) (Es : EffSemD16 I) : Graded.CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqReg9BA (E b) L r r' P
  | .eqLab b L t t' M => CEqLab9BA (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.Valid Es
  | j@(.lab _ _ _ _) => j.Valid Es

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- The meaning of a judgement in a moded safety relation (notes/concurrent/safety.md 3.2).  A
typing is valid in the relation of its mode, and has the predicates of its effect.  An equation
holds of the equality of thread trees, if what is valid in the relation is valid in SC. -/
def Graded.CJudg.SemIn (𝒮 : Safety.Moded T Sg) (E : Bool → EqSemD16 T) (Es : EffSemD16 I) :
    Graded.CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => 𝒮.ToSCGraded 𝓔 → CEqReg9BA (E b) L r r' P
  | .eqLab b L t t' M => 𝒮.ToSCGraded 𝓔 → CEqLab9BA (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.SafeIn 𝒮 ∧ j.Eff Es
  | j@(.lab _ _ _ _) => j.SafeIn 𝒮 ∧ j.Eff Es

end Ref

end SSA
