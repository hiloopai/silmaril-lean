module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffInst.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffGen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffInst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- The predicate on segments of `π`, in the machine of threads. -/
def stdPsi (I : Model 𝔸 𝒟 W) : Pred → I.Mt.SegPred
  | .ro => Machine.psiRo I.Mt
  | .det => Machine.psiDet I.Mt
  | .nb => Machine.psiNb I.Mt

/-- The predicates of effects of a model whose machine is equivariant, invents no name, has (W1),
and whose actions are local. -/
def _root_.SSA.Designated.SC.EffSem.std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) : EffSem I where
  Ψ := stdPsi I
  laws π := by
    have hE' := Model.mt_equivariant (I := I) hE
    have hI' := Model.mt_noInvent (I := I) hI hW1
    have hP := Model.mt_persAct (I := I) hL hW1
    cases π with
    | ro => exact Machine.segLaws_ro hE' hI' hW1 hP
    | det => exact Machine.segLaws_det hE' hI' hW1 hP
    | nb => exact Machine.segLaws_nb hE' hI' hW1 hP
  names π := by
    have hE' := Model.mt_equivariant (I := I) hE
    cases π with
    | ro => exact Machine.segNames_ro hE' (Model.mt_noInvent hI hW1) hW1
    | det => exact Machine.segNames_det hE'
    | nb => exact Machine.segNames_nb hE'
  ro_end hΨ hc _ hx :=
    Machine.psiRo_end (Model.mt_equivariant hE) hW1 (Model.mt_persAct hL hW1) hΨ hc hx

end Ref

end SSA.Designated
