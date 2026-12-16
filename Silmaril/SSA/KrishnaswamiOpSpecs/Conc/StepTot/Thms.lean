module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.Step.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/StepTot.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {l : S.LTy}

section

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hW1

/-- **The clause of the actions** in the total mode, for specifications that are valid. -/
theorem scTot_op (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {Sg : Specs I.toInterpretation}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : SafeRel.Op (scTot T) Sg.lift :=
  fun f => (SafeRel.opXAt_lift_iff _ _ _).2
    (scTot_opAt hE hW1 hI hL (Sg.sp f) (hSg f))

end

end Ref

end SSA.Specified
