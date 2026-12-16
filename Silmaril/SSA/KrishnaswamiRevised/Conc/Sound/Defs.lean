module

public import Silmaril.SSA.Krishnaswami.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqCong.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqEff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Sound.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {𝓔 : CEffAlgRev T}

/-- The meaning of a judgement.  `E b` is the equality of thread trees for the equations with the
flag `b`. -/
def CJudgRev.Sem (E : Bool → EqSemRev T) (Es : EffSem I) : CJudgRev T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegRev (E b) L r r' P
  | .eqLab b L t t' M => CEqLabRev (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.Valid Es
  | j@(.lab _ _ _ _) => j.Valid Es

/-- Two equalities of thread trees, one for each flag. -/
def EqSemRev.pick (E₀ E₁ : EqSemRev T) : Bool → EqSemRev T
  | false => E₀
  | true => E₁

end Ref

end SSA
