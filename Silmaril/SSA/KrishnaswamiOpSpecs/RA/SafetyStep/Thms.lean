module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.SafetyStep.Thms
public import Silmaril.SSA.KrishnaswamiErasure.RA.SafetyRel.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyStep.lean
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
  {I : Model 𝔸 𝒟 W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem}
  {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {l : S.LTy}

/-- **The clause of the actions**, for specifications that are valid. -/
theorem raPart_op {Sg : Specs I.toInterpretation} (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    SafeRel.Op (raPart R T) Sg.lift :=
  fun f => (SafeRel.opXAt_lift_iff _ _ _).2
    (raPart_opAt (Sg.sp f) (hSg f))

end Ref

end SSA.Specified
