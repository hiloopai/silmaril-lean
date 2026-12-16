module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.LawAgree.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolGoals.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- The trees of the two regions are two trees of the model before one continuation, at each part
of `P`, knowing the names of the environment and of the part, or more; the names known support the
two trees and the continuation; and the two trees agree along frames at the state of the part, if
both are safe as thread trees with the part. -/
def AgreeAt9BA (s s' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∃ (X : Type) (_ : Nominal 𝔸 X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
      s.den γ = Tree.bind (Tree.thrF a) k ∧ s'.den γ = Tree.bind (Tree.thrF a') k ∧
      Supports (↑D : Set 𝔸) a ∧ Supports (↑D : Set 𝔸) a' ∧ FunSupports (↑D : Set 𝔸) k ∧
      (Pool.SafeRetRev I.Mt T.sem D (Tree.thrF a) q.1 →
        Pool.SafeRetRev I.Mt T.sem D (Tree.thrF a') q.1 → I.Mt.AgreeNom D a a' q.1.1)

/-! ## The trees of the regions that start with a step -/

theorem den_observe9BA {A : S.Ty} (P : AssnD16 I (A :: Γ)) (r : CTm9BA T (A :: Γ) ξ.g l .reg)
    (γ : I.env Γ) :
    (CTm9BA.observe A P r).den γ =
      Tree.bind (Tree.thrF (I.observe A (P.fam γ))) fun a => r.den (γ, a) := by
  simp only [CTm9BA.den]

theorem den_op9BA {f : S.EOp} (v : Tm S .pure ξ.ctx (S.esrc f)) (r : CTm9BA T (S.etrg f :: Γ) ξ.c l .reg)
    (γ : I.env Γ) :
    (CTm9BA.op f v r).den γ =
      Tree.bind (Tree.thrF (I.act f (I.val v.lg γ))) ((CTm9BA.lam r).den γ) := by
  simp only [CTm9BA.den]

/-- The names of the environment support the continuation of a step. -/
theorem funSupports_lam9BA {A : S.Ty} (r : CTm9BA T (A :: Γ) ξ.c l .reg) (γ : I.env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : FunSupports (↑D : Set 𝔸) ((CTm9BA.lam r).den γ) :=
  (CTm9BA.funSupports_den (.lam r) γ).mono (Finset.coe_subset.2 hD)

end Ref

end SSA
