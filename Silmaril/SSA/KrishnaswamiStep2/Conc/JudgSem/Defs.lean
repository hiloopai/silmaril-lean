module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffValid.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetySC.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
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

/-- The safety clause of a judgement, thread by thread, (S).  For an equation: both sides are
valid.  The safety clause of the meaning of a judgement is `CJudg.Safe`, on runs. -/
def CJudg.SafeByThread : CJudg T 𝓔 → Prop
  | .reg .part L r P _ => CValidReg L r P
  | .reg .tot L r P _ => CValidRegT L r P
  | .lab .part L t M => CValidLab L t M
  | .lab .tot L t M => CValidLabT L t M
  | .eqReg _ L r r' P => CValidReg L r P ∧ CValidReg L r' P
  | .eqLab _ L t t' M => CValidLab L t M ∧ CValidLab L t' M

/-- The effect clause of a judgement on segments, for a reading `Es` of the predicates.  It does
not depend on the mode.  An equation has none.  The effect clause of the meaning of a judgement is
`CJudg.Eff`, on the order on runs. -/
def CJudg.EffSeg (Es : EffSem I) : CJudg T 𝓔 → Prop
  | .reg _ L r P ε => CEffReg Es L r P (𝓔.fx ε)
  | .lab _ L t M => CEffLab Es L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

/-- The reading of a judgement before the switch, as far as it does not depend on an equality of
thread trees: safe thread by thread, with the effect clause on segments. -/
def CJudg.ValidSeg (Es : EffSem I) (j : CJudg T 𝓔) : Prop := j.SafeByThread ∧ j.EffSeg Es

section SafeIn

variable {Sg : Specs I.toInterpretation}

/-- **(SC)**: what is valid in the relation is valid in SC.  The meaning of an equation is read on
the SC machine, so a rule of equality uses its typing premises through this. -/
def Safety.Moded.ToSC (𝒮 : Specified.Ref.Safety.Moded T Sg.lift) (𝓔 : CEffAlg T) : Prop :=
  ∀ j : CJudg T 𝓔, j.SafeIn 𝒮 → j.SafeByThread

end SafeIn

end Ref

end SSA.Vff77e904
