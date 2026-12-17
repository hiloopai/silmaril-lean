module

public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderFix.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.SoundRuns.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/SoundOrder.lean
   Revision 85c8a51549491e30ec0193ed6b5333229ba071b8.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-effect-gen.md. -/

/-! Effects of SC derivations at both modes under explicit semantic premises. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T}

/-- For each typing judgment require its run effects. This predicate gives no equation semantics. -/
def _root_.SSA.Designated.Ref.CJudg.EffR : CJudg T 𝓔 → Prop
  | .reg _ L r P ε => CEffRegR L r P (𝓔.fx ε)
  | .lab _ L t M => CEffLabR L t M
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.RunOrder
