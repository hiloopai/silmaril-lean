module

public import Silmaril.SSA.Krishnaswami.Conc.EffInst.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffGen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffInst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The predicate on segments of `π`, in the machine of threads. -/
def stdPsiD16 (I : ModelD16 𝔸 S W) : Pred → I.Mt.SegPred
  | .ro => Machine.psiRo I.Mt
  | .det => Machine.psiDet I.Mt
  | .nb => Machine.psiNb I.Mt

/-- The predicates of effects of a model whose machine is equivariant, invents no name, has (W1),
and whose actions are local. -/
def EffSemD16.std (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) : EffSemD16 I where
  Ψ := stdPsiD16 I
  laws π := by
    have hE' := ModelD16.mt_equivariant (I := I) hE
    have hI' := ModelD16.mt_noInvent (I := I) hI hW1
    have hP := ModelD16.mt_persAct (I := I) hL hW1
    cases π with
    | ro => exact Machine.segLaws_ro hE' hI' hW1 hP
    | det => exact Machine.segLaws_det hE' hI' hW1 hP
    | nb => exact Machine.segLaws_nb hE' hI' hW1 hP
  names π := by
    have hE' := ModelD16.mt_equivariant (I := I) hE
    cases π with
    | ro => exact Machine.segNames_ro hE' (ModelD16.mt_noInvent hI hW1) hW1
    | det => exact Machine.segNames_det hE'
    | nb => exact Machine.segNames_nb hE'
  ro_end hΨ hc _ hx :=
    Machine.psiRo_end (ModelD16.mt_equivariant hE) hW1 (ModelD16.mt_persAct hL hW1) hΨ hc hx

end Ref

end SSA
