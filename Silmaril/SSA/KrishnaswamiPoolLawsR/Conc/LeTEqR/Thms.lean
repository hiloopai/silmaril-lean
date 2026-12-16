module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LeTEq.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.LePoolR.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRTEq.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.Sound.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLawsR.Conc.LeTEqR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LeTEqR.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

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
  {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {R : FmlIn T Γ} {a b : CTm T (.base T.lck :: Γ) ξ.c l .reg}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hnb hL

/-- **`newlock[R]; a ≤ newlock[R]; (a ⊕ b)` on runs**, for two valid regions: the order on runs
is kept by a thread node (`Pool.LeR.thr`), and `a` is below `a ⊕ b` on runs, where no action of the
model is blocked. -/
theorem poolLeAtR_newlock_choice (hv : CValidReg L (.newlock R a) P)
    (hv' : CValidReg L (.newlock R (CTm.choice a b)) P) :
    PoolLeAtR (.newlock R a) (.newlock R (CTm.choice a b)) P :=
  proof_poolLeAtR_newlock_choice hE hI hW1 hnb hL hv hv'

/-- **The gap between the two readings of `≤`, on runs.**  For `a` and `b` two exits with two
values, and `newlock[R]; a` and `newlock[R]; (a ⊕ b)` valid at a precondition with a part at which
`R` has the empty part: `newlock[R]; a ≤ newlock[R]; (a ⊕ b)` holds of the equality of pools on
runs, and it does not hold of equality at a type. -/
theorem le_newlock_poolR_not_teq (hv : CValidReg L (.newlock R a) P)
    (hv' : CValidReg L (.newlock R (CTm.choice a b)) P) (γ : I.env Γ) (q : LPart 𝔸 W T.Fml)
    (hq : q ∈ P.sat γ) (hR : emp ∈ T.sem (R.at γ))
    (hab : ∀ ℓ : 𝔸, ∃ x y : I.lab l, x ≠ y ∧ a.den (γ, T.lckN.of ℓ) = Tree.ret x ∧
      b.den (γ, T.lckN.of ℓ) = Tree.ret y) :
    CEqReg (EqSem.poolR T hE hI hW1 hL) L
        (CTm.choice (.newlock R a) (.newlock R (CTm.choice a b)))
        (.newlock R (CTm.choice a b)) P ∧
      ¬ CEqReg (EqSem.ofTEq T hE hI hW1) L
        (CTm.choice (.newlock R a) (.newlock R (CTm.choice a b)))
        (.newlock R (CTm.choice a b)) P :=
  ⟨(ceqReg_poolR_le_iff hE hI hW1 hnb hL).2
      ⟨hv, hv', poolLeAtR_newlock_choice hE hI hW1 hnb hL hv hv'⟩,
    fun h => not_teqAt_le_newlock γ q hq hR hab ((ceqReg_ofTEq_iff_teqAt hE hI hW1).1 h)⟩

end Ref

end SSA.Designated
