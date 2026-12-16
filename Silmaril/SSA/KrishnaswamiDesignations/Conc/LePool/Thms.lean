module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.LePool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LePool.lean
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
  {L : LTyR T.parts Γ l} {r r' r'' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- **`r ⊕ r'` is valid if and only if `r` and `r'` are.** -/
theorem cValidReg_choice_iff :
    CValidReg L (CTm.choice r r') P ↔ CValidReg L r P ∧ CValidReg L r' P :=
  proof_cValidReg_choice_iff

/-- To show the same is to be below, both ways. -/
theorem poolEqAt_iff_le : PoolEqAt r r' P ↔ PoolLeAt r r' P ∧ PoolLeAt r' r P :=
  proof_poolEqAt_iff_le

theorem _root_.SSA.Designated.SC.PoolLeAt.refl (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) : PoolLeAt r r P :=
  fun _ _ _ _ _ _ => Pool.ShowsLeS.refl _ _ _ _

theorem _root_.SSA.Designated.SC.PoolLeAt.trans (h : PoolLeAt r r' P) (h' : PoolLeAt r' r'' P) : PoolLeAt r r''
    P :=
  _root_.SSA.Designated.SC.PoolLeAt.proof_trans h h'

/-- For two valid regions, to be below as pools is `Pool.Le` at each part: both are safe, and
what the pool of the first shows, the pool of the second shows. -/
theorem _root_.SSA.Designated.SC.PoolLeAt.le (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolLeAt r r' P)
    (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ) (D : Finset 𝔸) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) : Pool.LeRev I.Mt T.sem D (r.den γ) (r'.den γ) q.1 :=
  _root_.SSA.Designated.SC.PoolLeAt.proof_le hv hv' h γ q hq D hD hqD

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1 in
/-- **`r` is below `r ⊕ r'`**, as pools.  Nothing is asked to be safe. -/
theorem poolLeAt_choice_left (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    PoolLeAt r (CTm.choice r r') P :=
  proof_poolLeAt_choice_left hE hI hW1 r r' P

include hE hI hW1 in
/-- **`r'` is below `r ⊕ r'`**, as pools.  Nothing is asked to be safe. -/
theorem poolLeAt_choice_right (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) :
    PoolLeAt r' (CTm.choice r r') P :=
  proof_poolLeAt_choice_right hE hI hW1 r r' P

variable (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **If `r` is below `r'`, the choice of the two is below `r'`**, as pools, for two valid
regions: `r ⊕ r' ≤ r' ⊕ r'` by the congruence of the order for sequencing (`Pool.LeS.bind_right`),
and `r' ⊕ r' ≃ r'` by `flip-discard`. -/
theorem _root_.SSA.Designated.SC.PoolLeAt.choice (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolLeAt r r' P) : PoolLeAt (CTm.choice r r') r' P :=
  _root_.SSA.Designated.SC.PoolLeAt.proof_choice hE hI hW1 hL hv hv' h

/-- **Refinement, in the equality of pools, is the order of pools.**  The equation
`r ⊕ r' = r'` holds of the equality of pools if and only if `r` and `r'` are valid and, at each
part of the precondition, what the pool of `r` shows, the pool of `r'` shows. -/
theorem ceqReg_pool_le_iff :
    CEqReg (EqSem.pool T hE hI hW1 hL) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolLeAt r r' P :=
  proof_ceqReg_pool_le_iff hE hI hW1 hL

/-- The same, with `Pool.Le`: the equation `r ⊕ r' = r'` holds of the equality of pools if and
only if `r` and `r'` are valid and `r.den γ ≤ r'.den γ` at each part of the precondition. -/
theorem ceqReg_pool_le_iff' :
    CEqReg (EqSem.pool T hE hI hW1 hL) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧
        ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
          Pool.LeRev I.Mt T.sem D (r.den γ) (r'.den γ) q.1 := by
  rw [ceqReg_pool_le_iff]
  exact ⟨fun ⟨hv, hv', h⟩ => ⟨hv, hv', h.le hv hv'⟩,
    fun ⟨hv, hv', h⟩ => ⟨hv, hv', fun γ q hq D hD hqD => (h γ q hq D hD hqD).shows⟩⟩

/-- **In the equality of pools, `r = r'` if and only if `r ≤ r'` and `r' ≤ r`.** -/
theorem ceqReg_pool_iff_le :
    CEqReg (EqSem.pool T hE hI hW1 hL) L r r' P ↔
      CEqReg (EqSem.pool T hE hI hW1 hL) L (CTm.choice r r') r' P ∧
        CEqReg (EqSem.pool T hE hI hW1 hL) L (CTm.choice r' r) r P := by
  rw [ceqReg_pool_iff, ceqReg_pool_le_iff, ceqReg_pool_le_iff, poolEqAt_iff_le]
  exact ⟨fun ⟨hv, hv', h, h'⟩ => ⟨⟨hv, hv', h⟩, hv', hv, h'⟩,
    fun ⟨⟨hv, hv', h⟩, _, _, h'⟩ => ⟨hv, hv', h, h'⟩⟩

end Laws

end Ref

end SSA.Designated
