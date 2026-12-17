module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.EffRo.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffGens.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqSafe.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.SafetySound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Sound.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- The meaning of a judgement.  `E b` is the equality of thread trees for the equations with the
flag `b`. -/
def CJudg.SemSeg (E : Bool → EqSem T) (Es : EffSem I) : CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => CEqReg (E b) L r r' P
  | .eqLab b L t t' M => CEqLab (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.ValidSeg Es
  | j@(.lab _ _ _ _) => j.ValidSeg Es

variable {Sg : Specs I.toInterpretation} {Ax : CAx T}

/-- The meaning of a judgement in a moded safety relation (notes/concurrent/safety.md 3.2).  A
typing is valid in the relation of its mode, and has the predicates of its effect.  An equation
holds of the equality of thread trees, if what is valid in the relation is valid in SC. -/
def CJudg.SemInSeg (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (E : Bool → EqSem T) (Es : EffSem I) :
    CJudg T 𝓔 → Prop
  | .eqReg b L r r' P => Safety.Moded.ToSC 𝒮 𝓔 → CEqReg (E b) L r r' P
  | .eqLab b L t t' M => Safety.Moded.ToSC 𝒮 𝓔 → CEqLab (E b) L t t' M
  | j@(.reg _ _ _ _ _) => j.SafeIn 𝒮 ∧ j.EffSeg Es
  | j@(.lab _ _ _ _) => j.SafeIn 𝒮 ∧ j.EffSeg Es

end Ref

end SSA.Vff77e904
