module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaRules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetySound.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

@[expose] public section

namespace SSA.Lockset

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}

/-- The safety clause of a typing in a moded safety relation: the typing is valid in the relation
of its mode.  Nothing is said of an equation. -/
def CJudg.TySafeIn (𝒮 : Specified.Ref.Safety.Moded T Sg) : CJudg T 𝓔 → Prop
  | .reg μ L r P _ => (𝒮.rel μ).ValidReg L r P
  | .lab μ L t M => (𝒮.rel μ).ValidLab L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.Lockset
