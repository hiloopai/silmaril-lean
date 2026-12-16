module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.LawAgree.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolLawBase.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostAlong.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

/-- The trees of the two regions are two trees of the model before one continuation, at each part
of `P`, knowing the names of the environment and of the part, or more; the names known support the
two trees and the continuation; and the two trees agree along frames at the state of the part, if
both are safe as thread trees with the part. -/
def AgreeAtD16 (s s' : CTmD16 T Γ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    ∃ (X : Type) (_ : Nominal 𝔸 X) (a a' : I.T X) (k : X → T.Tr (I.lab l)),
      s.den γ = Tree.bind (Tree.thrF a) k ∧ s'.den γ = Tree.bind (Tree.thrF a') k ∧
      Supports (↑D : Set 𝔸) a ∧ Supports (↑D : Set 𝔸) a' ∧ FunSupports (↑D : Set 𝔸) k ∧
      (Pool.SafeRetRev I.Mt T.sem D (Tree.thrF a) q.1 →
        Pool.SafeRetRev I.Mt T.sem D (Tree.thrF a') q.1 → I.Mt.AgreeNom D a a' q.1.1)

/-! ## The trees of the regions that start with a step -/

theorem den_observeD16 {A : S.Ty} (P : AssnD16 I (A :: Γ)) (r : CTmD16 T (A :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.observe A P r).den γ =
      Tree.bind (Tree.thrF (I.observe A (P.fam γ))) ((CTmD16.lam r).den γ) := by
  simp only [CTmD16.den]

theorem den_opD16 {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (r : CTmD16 T (S.etrg f :: Γ) l .reg)
    (γ : I.env Γ) :
    (CTmD16.op f v r).den γ =
      Tree.bind (Tree.thrF (I.act f (I.val v γ))) ((CTmD16.lam r).den γ) := by
  simp only [CTmD16.den]

/-- The names of a part are names of its state. -/
theorem supp_state_subD16 {q : Part 𝔸 W T.Fml} {D : Finset 𝔸} (h : supp q ⊆ D) : supp q.1 ⊆ D :=
  fun a ha => h (by
    rw [show q = (q.1, q.2) from rfl, supp_prod]
    exact Finset.mem_union_left _ ha)

/-- The state of a part of `P ∗ F`, for `P` an assertion about the state, has a part in `P`. -/
theorem state_mem_starD16 {P : AssnD16 I Γ} {F : CAssnD16 T Γ} {γ : I.env Γ} {q : LPart 𝔸 W T.Fml}
    (hq : q ∈ ((liftAD16 T P).star F).sat γ) : q.1.1 ∈ SepAlg.star (P.sat γ) Set.univ := by
  obtain ⟨q₁, f, h1, -, hj⟩ := hq
  exact ⟨q₁.1.1, f.1.1, (mem_liftAD16.1 h1).1, trivial, (lpart_join_iff.1 hj).1⟩

/-- The names of the environment support the continuation of a step. -/
theorem funSupports_lamD16 {A : S.Ty} (r : CTmD16 T (A :: Γ) l .reg) (γ : I.env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : FunSupports (↑D : Set 𝔸) ((CTmD16.lam r).den γ) :=
  (CTmD16.funSupports_den (.lam r) γ).mono (Finset.coe_subset.2 hD)

end Ref

end SSA
