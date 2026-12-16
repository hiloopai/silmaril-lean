module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqDet.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqAt.Thms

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

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the first
segment of the tree of `r` refines that of `r'` along frames, with the same ends. -/
def _root_.SSA.Designated.SC.CRefReg (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.RefNom D (Tree.cut (r.den γ)) (Tree.cut (r'.den γ)) q.1.1

/-- A region refines itself. -/
theorem _root_.SSA.Designated.SC.CRefReg.refl (r : CTm T Γ ξ l .reg) (P : CAssn T Γ) : CRefReg r r P :=
  fun _ _ _ _ _ _ => (Machine.agreeNom_iff.1 (Machine.AgreeNom.refl _ _ _)).1

/-- Two regions whose first segments agree along frames: the first refines the second. -/
theorem _root_.SSA.Designated.SC.CRefReg.of_agree {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      I.Mt.AgreeNom D (Tree.cut (r.den γ)) (Tree.cut (r'.den γ)) q.1.1) : CRefReg r r' P :=
  fun γ q hq D hD hqD => (Machine.agreeNom_iff.1 (h γ q hq D hD hqD)).1

end Ref

end SSA.Designated
