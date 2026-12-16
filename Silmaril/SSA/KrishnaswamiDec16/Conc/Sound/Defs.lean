module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqCong.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqEff.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqUnif.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Sound.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : CEffAlgD16 T}

/-- The meaning of a judgement.  `E b` is the equality of thread trees for the equations with the
flag `b`. -/
def CJudgD16.Sem (E : Bool → EqSemD16 T) (Es : EffSemD16 I) : CJudgD16 T 𝓔 → Prop
  | .eqReg b L r r' P => CEqRegD16 (E b) L r r' P
  | .eqLab b L t t' M => CEqLabD16 (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.Valid Es
  | j@(.lab _ _ _ _) => j.Valid Es

/-- Two equalities of thread trees, one for each flag. -/
def EqSemD16.pick (E₀ E₁ : EqSemD16 T) : Bool → EqSemD16 T
  | false => E₀
  | true => E₁

end Ref

end SSA
