module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Defs
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Conc.LePoolR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LePoolR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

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
  {L : LTyR T.parts Γ l} {r r' r'' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅)

include hE hI hW1 hnb in
/-- **`r` is below `r ⊕ r'`**, on runs, for a valid `r`. -/
theorem poolLeAtR_choice_left (hv : CValidReg L r P) (r' : CTm T Γ ξ l .reg) :
    PoolLeAtR r (CTm.choice r r') P :=
  proof_poolLeAtR_choice_left hE hI hW1 hnb hv r'

include hE hI hW1 hnb in
/-- **`r'` is below `r ⊕ r'`**, on runs, for a valid `r'`. -/
theorem poolLeAtR_choice_right (r : CTm T Γ ξ l .reg) (hv' : CValidReg L r' P) :
    PoolLeAtR r' (CTm.choice r r') P :=
  proof_poolLeAtR_choice_right hE hI hW1 hnb r hv'

variable (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hnb hL

/-- **The bridge at a region, on runs.**  Two regions that are valid and are two trees of the model
that agree along frames, before one continuation, are equal on runs at each part of the
precondition, where no action of the model blocks. -/
theorem _root_.SSA.Designated.SC.AgreeAt.poolEqAtR {s s' : CTm T Γ ξ l .reg} (h : AgreeAt s s' P)
    (hv : CValidReg L s P) (hv' : CValidReg L s' P) : PoolEqAtR s s' P :=
  _root_.SSA.Designated.SC.AgreeAt.proof_poolEqAtR hE hI hW1 hnb hL h hv hv'

/-- **If `r` is below `r'`, the choice of the two is below `r'`**, on runs, for two valid regions:
`r ⊕ r' ≤ r' ⊕ r'` by the congruence of the order on runs for sequencing (`Pool.LeR.bind_right`),
and `r' ⊕ r' ≃ r'` by `flip-discard`. -/
theorem _root_.SSA.Designated.SC.PoolLeAtR.choice (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolLeAtR r r' P) : PoolLeAtR (CTm.choice r r') r' P :=
  _root_.SSA.Designated.SC.PoolLeAtR.proof_choice hE hI hW1 hnb hL hv hv' h

/-- **Refinement, in the equality of pools on runs, is the order on runs.**  The equation
`r ⊕ r' = r'` holds of the equality of pools on runs if and only if `r` and `r'` are valid and, at
each part of the precondition, what the pool of `r` shows, the pool of `r'` shows, and where the pool
of `r` is stuck, the pool of `r'` is. -/
theorem ceqReg_poolR_le_iff :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAtR r r' P :=
  proof_ceqReg_poolR_le_iff hE hI hW1 hnb hL

/-- The same, with `Pool.LeRet`: the equation `r ⊕ r' = r'` holds of the equality of pools on runs
if and only if `r` and `r'` are valid and `r.den γ ≤ r'.den γ` on runs at each part of the
precondition. -/
theorem ceqReg_poolR_le_iff' :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧
        ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
          Pool.LeRet I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  proof_ceqReg_poolR_le_iff' hE hI hW1 hnb hL

/-- **In the equality of pools on runs, `r = r'` if and only if `r ≤ r'` and `r' ≤ r`.** -/
theorem ceqReg_poolR_iff_le :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L r r' P ↔
      CEqReg (EqSem.poolR T hE hI hW1 hL) L (CTm.choice r r') r' P ∧
        CEqReg (EqSem.poolR T hE hI hW1 hL) L (CTm.choice r' r) r P :=
  proof_ceqReg_poolR_iff_le hE hI hW1 hnb hL

end Laws

end Ref

end SSA.Designated
