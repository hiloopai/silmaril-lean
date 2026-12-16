module

public import Silmaril.SSA.Krishnaswami.Conc.EffInst.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffInst.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

theorem proof_stdPsi_laws (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) (π : Pred) :
    I.Mt.SegLaws (stdPsi I π) := by
  have hE' := Model.mt_equivariant (I := I) hE
  have hI' := Model.mt_noInvent (I := I) hI hW1
  have hP := Model.mt_persAct (I := I) hL hW1
  cases π with
  | ro => exact Machine.segLaws_ro hE' hI' hW1 hP
  | det => exact Machine.segLaws_det hE' hI' hW1 hP
  | nb => exact Machine.segLaws_nb hE' hI' hW1 hP

theorem proof_stdPsi_names (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (π : Pred) : I.Mt.SegNames (stdPsi I π) := by
  have hE' := Model.mt_equivariant (I := I) hE
  cases π with
  | ro => exact Machine.segNames_ro hE' (Model.mt_noInvent hI hW1) hW1
  | det => exact Machine.segNames_det hE'
  | nb => exact Machine.segNames_nb hE'

end Ref

end SSA
