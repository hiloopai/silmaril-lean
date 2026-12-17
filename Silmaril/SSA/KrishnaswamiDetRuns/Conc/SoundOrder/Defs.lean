module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.SoundRuns.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderFix.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundOrder.lean
   Revision 4b3f8f5b7262073b5b7288ca9a6c4dc4423496b1. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- Region and label judgments constrain run effects. Equations have no effect obligation here. -/
def CJudg.EffR : CJudg T 𝓔 → Prop
  | .reg _ L r P ε => SC.CEffRegR L r P (𝓔.fx ε)
  | .lab _ L t M => SC.CEffLabR L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end SSA.V4b3f8f5b.Ref
