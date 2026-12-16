module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqDet.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.EqTEqDet

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDet.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  {L : LTyRD16 T.parts Γ l}
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **The rule `det`, for a right side that is valid in the total mode.**  The region `r` refines
`r'`, and is not blocked (`nb`); `r'` is deterministic and not blocked (`det`, `nb`), and valid in
the total mode.  Then the two regions are equal at the type. -/
theorem teqAt_det_totalD16 {P : CAssnD16 T Γ} {r r' : CTmD16 T Γ l .reg} {L₁ L₂ Lt : LTyRD16 T.parts Γ l}
    {δ δ' : Fx} (href : CRefRegD16 r r' P)
    (hnb : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L₁ r P δ) (hδ : δ.has .nb)
    (heff' : CEffRegD16 (EffSemD16.std hE hI hW1 hL) L₂ r' P δ') (hdet : δ'.has .det)
    (hnb' : δ'.has .nb) (htot : CValidRegTD16 Lt r' P)
    (hv : CValidRegD16 L r P) (hv' : CValidRegD16 L r' P) : TEqAtD16 L r r' P :=
  proof_teqAt_det_totalD16 hE hI hW1 hL href hnb hδ heff' hdet hnb' htot hv hv'

end Laws

end Ref

end SSA
