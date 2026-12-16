module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.JudgSem.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetySC.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/JudgSem.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-! ## The safety clause in a safety relation and in SC (notes/concurrent/safety.md 3.1) -/

section SafeIn

variable {Sg : Specs I.toInterpretation}

/-- **(SC)**: what is valid in the relation is valid in SC.  The meaning of an equation is read on
the SC machine, so a rule of equality uses its typing premises through this. -/
def Safety.Moded.ToSC (𝒮 : Safety.Moded T Sg.lift) (𝓔 : CEffAlg T) : Prop :=
  ∀ j : CJudg T 𝓔, CJudg.SafeIn 𝒮 j → j.Safe

end SafeIn

end Ref

end SSA.Specified
