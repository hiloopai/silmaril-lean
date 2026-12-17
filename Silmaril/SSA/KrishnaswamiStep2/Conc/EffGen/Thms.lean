module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.EffAlg.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffGen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/EffGen.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- Action promises agree with the base machine. -/
structure CEffAlg.ActValid {T : ThrModel I.toInterpretation 𝒩} (𝓔 : CEffAlg T) : Prop where
  ro_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), 𝓔.pred .ro (𝓔.act f v) →
    I.ReadOnly f
  det_act : ∀ {Γ : Ctx S} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)), 𝓔.pred .det (𝓔.act f v) →
    I.Deterministic f

end Ref

end SSA.Vff77e904
