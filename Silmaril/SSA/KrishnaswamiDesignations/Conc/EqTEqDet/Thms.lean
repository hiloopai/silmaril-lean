module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDet.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EqTEqDet

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqDet.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyR T.parts Γ l}
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **The rule `det`, for a right side that is valid in the total mode.**  The region `r` refines
`r'`, and is not blocked (`nb`); `r'` is deterministic and not blocked (`det`, `nb`), and valid in
the total mode.  Then the two regions are equal at the type. -/
theorem teqAt_det_total {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} {L₁ L₂ Lt : LTyR T.parts Γ l}
    {δ δ' : Fx} (href : CRefReg r r' P)
    (hnb : CEffReg (EffSem.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffReg (EffSem.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegT Lt r' P)
    (hv : CValidReg L r P) (hv' : CValidReg L r' P) : TEqAt L r r' P :=
  proof_teqAt_det_total hE hI hW1 hL href hnb hδ heff' hdet hnb' htot hv hv'

end Laws

end Ref

end SSA.Designated
