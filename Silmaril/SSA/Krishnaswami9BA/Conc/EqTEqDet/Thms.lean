module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqDet.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EqTEqDet

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDet.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyRD16 T.parts Γ l}
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **The rule `det`, for a right side that is valid in the total mode.**  The region `r` refines
`r'`, and is not blocked (`nb`); `r'` is deterministic and not blocked (`det`, `nb`), and valid in
the total mode.  Then the two regions are equal at the type. -/
theorem teqAt_det_total9BA {P : CAssnD16 T Γ} {r r' : CTm9BA T Γ ξ l .reg} {L₁ L₂ Lt : LTyRD16 T.parts Γ l}
    {δ δ' : Fx} (href : CRefReg9BA r r' P)
    (hnb : CEffReg9BA (EffSemD16.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffReg9BA (EffSemD16.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegT9BA Lt r' P)
    (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P) : TEqAt9BA L r r' P :=
  proof_teqAt_det_total9BA hE hI hW1 hL href hnb hδ heff' hdet hnb' htot hv hv'

end Laws

end Ref

end SSA
