module

public import Silmaril.SSA.Krishnaswami.Conc.EqTEqAt.Thms
public import Silmaril.SSA.Krishnaswami.Thread.DetTotal.Thms
public import Silmaril.SSA.Krishnaswami.Thread.TEqAgreeCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDet.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The rule `det` for a right side that is valid in the total mode: the regions
(notes/concurrent/theorems.md (L3) (d); notes/concurrent/equations.md 4.10, 4.11)

The region-level form of `Machine.RefNom.agreeNom_of_det_total` (`Thread/DetTotal.lean`), as
`teqAt_discard` is that of `Machine.TEq.discard_ro`.  No rule is added and no law: the premises are
those of validity and one of refinement.

* `CRefReg r r' P`: at each part of `P`, the first segment of the tree of `r` refines that of
  `r'` along frames, with the same ends.  It is the meaning of `r ≲ r'` that the theorem of
  trees takes.  The calculus defines `r ≲ r'` as the equation of the ghost choice of `r` and `r'`
  with `r'` (equations 4.11); the step from that equation to `CRefReg` is `CRefReg.of_choice`
  (`Conc/EqTEqDetLe.lean`), and the rule with that premise is `teqAt_det` there.  That the
  ends are the same is no loss where `r'` has `det`: an end of its first segment is an exit or
  `stop` (`thrGen`, decision 31), so the ends of `r`, which are ends of `r'`, are too.
* `CRefReg.refl`, `CRefReg.of_agree`: a region refines itself, and one that agrees with it.
* `teqAt_det_total`: `r` refines `r'`; `r` has `nb`; `r'` has `det` and `nb`, and is valid in the
  total mode.  Then `r` and `r'` are equal at the type.

The effect of `r'` is asked to have `nb` beside `det`: the calculus says that `det(ε')` gives
`nb(ε')`, and the effect clause at `det` alone does not (`Machine.DetCounter.det_false`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the first
segment of the tree of `r` refines that of `r'` along frames, with the same ends. -/
def CRefReg (r r' : CTm T Γ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.RefNom D (Tree.cut (r.den γ)) (Tree.cut (r'.den γ)) q.1.1

/-- A region refines itself. -/
theorem CRefReg.refl (r : CTm T Γ l .reg) (P : CAssn T Γ) : CRefReg r r P :=
  fun _ _ _ _ _ _ => (Machine.agreeNom_iff.1 (Machine.AgreeNom.refl _ _ _)).1

/-- Two regions whose first segments agree along frames: the first refines the second. -/
theorem CRefReg.of_agree {r r' : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      I.Mt.AgreeNom D (Tree.cut (r.den γ)) (Tree.cut (r'.den γ)) q.1.1) : CRefReg r r' P :=
  fun γ q hq D hD hqD => (Machine.agreeNom_iff.1 (h γ q hq D hD hqD)).1

end Ref

end SSA
