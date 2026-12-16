module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyNode.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Judg.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T}

/-! ## The safety clause in a safety relation (notes/concurrent/safety.md 3.1) -/

section SafeIn

variable {Sg : OpSpecs T}

/-- The safety clause of a judgement in a moded safety relation: a typing is valid in the relation
of its mode.  For an equation: both sides are valid, in the relation of the partial mode. -/
def CJudg.SafeIn (𝒮 : Safety.Moded T Sg) : CJudg T 𝓔 → Prop
  | .reg μ L r P _ => (𝒮.rel μ).ValidReg L r P
  | .lab μ L t M => (𝒮.rel μ).ValidLab L t M
  | .eqReg _ L r r' P => (𝒮.rel .part).ValidReg L r P ∧ (𝒮.rel .part).ValidReg L r' P
  | .eqLab _ L t t' M => (𝒮.rel .part).ValidLab L t M ∧ (𝒮.rel .part).ValidLab L t' M

end SafeIn

end Ref

end SSA.Specified
