module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Conc.EffOrderGen.Thms
public import Silmaril.SSA.KrishnaswamiDetRuns.Conc.EffOrderFix.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffStd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundOrder.lean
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

/-- **The effect clause of a judgement**: on the order on runs, of a typing, at its effect, in
either mode.  Nothing is said of an equation.  (The clause on segments, of the reading before the
switch, is `CJudg.EffSeg`.) -/
def CJudg.Eff : CJudg T 𝓔 → Prop
  | .reg _ L r P ε => V4b3f8f5b.SC.CEffRegR L r P (𝓔.fx ε)
  | .lab _ L t M => V4b3f8f5b.SC.CEffLabR L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.Vff77e904
