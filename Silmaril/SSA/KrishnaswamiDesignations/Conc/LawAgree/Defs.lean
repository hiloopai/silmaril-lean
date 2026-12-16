module

public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolLawBase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LawAgree.lean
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

/-- The trees of the two regions are two trees of the model before one continuation, at each part
of `P`, knowing the names of the environment and of the part, or more; the names known support the
two trees and the continuation; and the two trees agree along frames at the state of the part, if
both are safe as thread trees with the part. -/
def _root_.SSA.Designated.SC.AgreeAt (s s' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∃ (X : Type) (_ : Nominal 𝔸 X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
      s.den γ = Tree.bind (Tree.thrF a) k ∧ s'.den γ = Tree.bind (Tree.thrF a') k ∧
      Supports (↑D : Set 𝔸) a ∧ Supports (↑D : Set 𝔸) a' ∧ FunSupports (↑D : Set 𝔸) k ∧
      (Pool.SafeRetRev I.Mt T.sem D (Tree.thrF a) q.1 →
        Pool.SafeRetRev I.Mt T.sem D (Tree.thrF a') q.1 → I.Mt.AgreeNom D a a' q.1.1)

/-! ## The trees of the regions that start with a step -/

theorem den_observe {A : S.Ty} (P : Assn I.toInterpretation (A :: Γ))
    (r : CTm T (A :: Γ) ξ.g l .reg)
    (γ : I.env Γ) :
    (CTm.observe A P r).den γ =
      Tree.bind (Tree.thrF (I.observe A (P.fam γ))) fun a => r.den (γ, a) := by
  simp only [CTm.den]

theorem den_op {f : S.EOp} (v : Tm S .pure ξ.ctx (S.esrc f)) (r : CTm T (S.etrg f :: Γ) ξ.c l .reg)
    (γ : I.env Γ) :
    (CTm.op f v r).den γ =
      Tree.bind (Tree.thrF (I.act f (I.val v.lg γ))) ((CTm.lam r).den γ) := by
  simp only [CTm.den]

/-- The names of a part are names of its state. -/
theorem supp_state_sub {q : Part 𝔸 W T.Fml} {D : Finset 𝔸} (h : supp q ⊆ D) : supp q.1 ⊆ D :=
  fun a ha => h (by
    rw [show q = (q.1, q.2) from rfl, supp_prod]
    exact Finset.mem_union_left _ ha)

/-- The state of a part of `P ∗ F`, for `P` an assertion about the state, has a part in `P`. -/
theorem state_mem_star {P : Assn I.toInterpretation Γ} {F : CAssn T Γ} {γ : I.env Γ}
    {q : LPart 𝔸 W T.Fml}
    (hq : q ∈ ((liftA T P).star F).sat γ) : q.1.1 ∈ SepAlg.star (P.sat γ) Set.univ := by
  obtain ⟨q₁, f, h1, -, hj⟩ := hq
  exact ⟨q₁.1.1, f.1.1, (mem_liftA.1 h1).1, trivial, (lpart_join_iff.1 hj).1⟩

/-- The names of the environment support the continuation of a step. -/
theorem funSupports_lam {A : S.Ty} (r : CTm T (A :: Γ) ξ.c l .reg) (γ : I.env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : FunSupports (↑D : Set 𝔸) ((CTm.lam r).den γ) :=
  (CTm.funSupports_den (.lam r) γ).mono (Finset.coe_subset.2 hD)

end Ref

end SSA.Designated
