module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LeTEq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.LeTEq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LeTEq.lean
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
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- **(b), left to right.**  `r ⊕ r' ≈_T r'` gives that the first segment of `r` is below that
of `r'`, with ends related by `≈_T`. -/
theorem _root_.SSA.Designated.SC.TEqAt.segLeAt_of_le (h : TEqAt L (CTm.choice r r') r' P) : SegLeAt L r r' P :=
  _root_.SSA.Designated.SC.TEqAt.proof_segLeAt_of_le h

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- **(b), right to left.**  Two valid regions with the first segment of `r` below that of
`r'`, and ends related by `≈_T`: `r ⊕ r' ≈_T r'`. -/
theorem _root_.SSA.Designated.SC.SegLeAt.teqAt_le (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : SegLeAt L r r' P) : TEqAt L (CTm.choice r r') r' P :=
  _root_.SSA.Designated.SC.SegLeAt.proof_teqAt_le hE hI hW1 hv hv' h

/-- **Refinement, in equality at a type, is refinement of the first segment.**
`r ⊕ r' ≈_T r'` if and only if `r` and `r'` are valid and, at each part of the precondition,
the first segment of `r` is below that of `r'` along frames, with ends related by `≈_T`. -/
theorem teqAt_le_iff :
    TEqAt L (CTm.choice r r') r' P ↔ CValidReg L r P ∧ CValidReg L r' P ∧ SegLeAt L r r' P :=
  ⟨fun h => ⟨(cValidReg_choice_iff.1 h.valid_left).1, h.valid_right, h.segLeAt_of_le⟩,
    fun ⟨hv, hv', h⟩ => h.teqAt_le hE hI hW1 hv hv'⟩

/-- The same, of an equation of the instance `EqSem.ofTEq`. -/
theorem ceqReg_ofTEq_le_iff :
    CEqReg (EqSem.ofTEq T hE hI hW1) L (CTm.choice r r') r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ SegLeAt L r r' P :=
  (ceqReg_ofTEq_iff_teqAt hE hI hW1).trans (teqAt_le_iff hE hI hW1)

/-- **In equality at a type, `r = r'` if and only if `r ≤ r'` and `r' ≤ r`.** -/
theorem teqAt_iff_le :
    TEqAt L r r' P ↔ TEqAt L (CTm.choice r r') r' P ∧ TEqAt L (CTm.choice r' r) r P :=
  proof_teqAt_iff_le hE hI hW1

/-- **`r ≤ r ⊕ r'`**, in equality at a type, for two valid regions. -/
theorem teqAt_le_choice_left (hv : CValidReg L r P) (hv' : CValidReg L r' P) :
    TEqAt L (CTm.choice r (CTm.choice r r')) (CTm.choice r r') P :=
  proof_teqAt_le_choice_left hE hI hW1 hv hv'

/-- **`r' ≤ r ⊕ r'`**, in equality at a type, for two valid regions. -/
theorem teqAt_le_choice_right (hv : CValidReg L r P) (hv' : CValidReg L r' P) :
    TEqAt L (CTm.choice r' (CTm.choice r r')) (CTm.choice r r') P :=
  proof_teqAt_le_choice_right hE hI hW1 hv hv'

end Laws

/-! ## Under a thread node it is equality: `newlock` -/

section Newlock

variable {R : FmlIn T Γ} {a a' b : CTm T (.base T.lck :: Γ) ξ.c l .reg}

/-- **Under `newlock`, `≤` in equality at a type is equality.**  Let
`newlock[R]; a ≤ newlock[R]; a'` in equality at a type.  Then `a` and `a'` are equal at the type
at each part that the clause of `newlock` gives from a part of the precondition: the name of the
lock is new, and the part is the rest of the part beside a part of the formula, with the cell of
the lock. -/
theorem _root_.SSA.Designated.SC.TEqAt.of_le_newlock
    (h : TEqAt L (CTm.choice (.newlock R a) (.newlock R a')) (.newlock R a') P) (γ : I.env Γ)
    (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ) (D : Finset 𝔸) (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {ℓ : 𝔸} {pR p₀ p' : Part 𝔸 W T.Fml} (hpR : pR ∈ T.sem (R.at γ))
    (hj : Join pR p₀ q.1) (hℓ : ℓ ∉ D)
    (hj' : Join p₀ (cell W ℓ (LCell.full false (R.at γ))) p') :
    I.Mt.TEqRev T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) (insert ℓ D)
      (a.den (γ, T.lckN.of ℓ)) (a'.den (γ, T.lckN.of ℓ)) p' :=
  _root_.SSA.Designated.SC.TEqAt.proof_of_le_newlock h γ q hq D hD hqD hpR hj hℓ hj'

/-- **`newlock[R]; a ≤ newlock[R]; (a ⊕ b)` is false in equality at a type**, for `a` and `b`
two exits with two values, at a precondition with a part at which the formula `R` has the empty
part. -/
theorem not_teqAt_le_newlock (γ : I.env Γ) (q : LPart 𝔸 W T.Fml) (hq : q ∈ P.sat γ)
    (hR : emp ∈ T.sem (R.at γ))
    (hab : ∀ ℓ : 𝔸, ∃ x y : I.lab l, x ≠ y ∧ a.den (γ, T.lckN.of ℓ) = Tree.ret x ∧
      b.den (γ, T.lckN.of ℓ) = Tree.ret y) :
    ¬ TEqAt L (CTm.choice (.newlock R a) (.newlock R (CTm.choice a b)))
      (.newlock R (CTm.choice a b)) P :=
  proof_not_teqAt_le_newlock γ q hq hR hab

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

/-- **`newlock[R]; a ≤ newlock[R]; (a ⊕ b)` as pools**, for two valid regions: the order of
pools is kept by a thread node (`Pool.LeS.thr`), and `a` is below `a ⊕ b`. -/
theorem poolLeAt_newlock_choice (hv : CValidReg L (.newlock R a) P)
    (hv' : CValidReg L (.newlock R (CTm.choice a b)) P) :
    PoolLeAt (.newlock R a) (.newlock R (CTm.choice a b)) P :=
  proof_poolLeAt_newlock_choice hE hI hW1 hL hv hv'

/-- **The gap between the two readings of `≤`.**  For `a` and `b` two exits with two values, and
`newlock[R]; a` and `newlock[R]; (a ⊕ b)` valid at a precondition with a part at which `R` has
the empty part: `newlock[R]; a ≤ newlock[R]; (a ⊕ b)` holds of the equality of pools, and it
does not hold of equality at a type. -/
theorem le_newlock_pool_not_teq (hv : CValidReg L (.newlock R a) P)
    (hv' : CValidReg L (.newlock R (CTm.choice a b)) P) (γ : I.env Γ) (q : LPart 𝔸 W T.Fml)
    (hq : q ∈ P.sat γ) (hR : emp ∈ T.sem (R.at γ))
    (hab : ∀ ℓ : 𝔸, ∃ x y : I.lab l, x ≠ y ∧ a.den (γ, T.lckN.of ℓ) = Tree.ret x ∧
      b.den (γ, T.lckN.of ℓ) = Tree.ret y) :
    CEqReg (EqSem.pool T hE hI hW1 hL) L
        (CTm.choice (.newlock R a) (.newlock R (CTm.choice a b)))
        (.newlock R (CTm.choice a b)) P ∧
      ¬ CEqReg (EqSem.ofTEq T hE hI hW1) L
        (CTm.choice (.newlock R a) (.newlock R (CTm.choice a b)))
        (.newlock R (CTm.choice a b)) P :=
  ⟨(ceqReg_pool_le_iff hE hI hW1 hL).2 ⟨hv, hv', poolLeAt_newlock_choice hE hI hW1 hL hv hv'⟩,
    fun h => not_teqAt_le_newlock γ q hq hR hab ((ceqReg_ofTEq_iff_teqAt hE hI hW1).1 h)⟩

end Newlock

end Ref

end SSA.Designated
