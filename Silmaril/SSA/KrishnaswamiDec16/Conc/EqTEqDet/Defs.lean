module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqDet.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqAt.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqDet.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the first
segment of the tree of `r` refines that of `r'` along frames, with the same ends. -/
def CRefRegD16 (r r' : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.RefNom D (Tree.cut (r.den γ)) (Tree.cut (r'.den γ)) q.1.1

/-- A region refines itself. -/
theorem CRefRegD16.refl (r : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) : CRefRegD16 r r P :=
  fun _ _ _ _ _ _ => (Machine.agreeNom_iff.1 (Machine.AgreeNom.refl _ _ _)).1

/-- Two regions whose first segments agree along frames: the first refines the second. -/
theorem CRefRegD16.of_agree {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}
    (h : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      I.Mt.AgreeNom D (Tree.cut (r.den γ)) (Tree.cut (r'.den γ)) q.1.1) : CRefRegD16 r r' P :=
  fun γ q hq D hD hqD => (Machine.agreeNom_iff.1 (h γ q hq D hD hqD)).1

end Ref

end SSA
