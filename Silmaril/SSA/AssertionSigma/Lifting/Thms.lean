module

public import Silmaril.SSA.AssertionSigma.Lifting.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Lifting

/-! # The lifting monad of a presheaf dominance (*SSA v2*, `lab-sigma.md` §2.1) -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory Opposite

universe u

variable {C : Type u} [SmallCategory C] (D : Dominance C) {A B E : PSh C}

@[simp] theorem decode_classify (p : D.Map A B) : D.decode (D.classify p) = p :=
  Proofs.decode_classify D p

@[simp] theorem classify_decode (g : A ⟶ D.liftObj B) : D.classify (D.decode g) = g :=
  Proofs.classify_decode D g

theorem classify_comp (f : A ⟶ B) (q : D.Map B E) :
    D.classify ((D.ofHom f).comp q) = f ≫ D.classify q :=
  Proofs.classify_comp D f q

/-- Natural bijection between open partial maps and total maps into the lift. -/
def liftEquiv (A B : PSh C) : D.Map A B ≃ (A ⟶ D.liftObj B) :=
  ⟨D.classify, D.decode, D.decode_classify, D.classify_decode⟩

/-- Lift partial elements, extending partial maps to total maps on lifts. -/
def right : D.Partial ⥤ PSh C :=
  Adjunction.rightAdjointOfEquiv (F := D.inclusion) (G_obj := fun B => D.liftObj B.obj)
    (fun A B => D.liftEquiv A B.obj) (fun _ _ _ f q => D.classify_comp f q)

def adjunction : D.inclusion ⊣ D.right :=
  Adjunction.adjunctionOfEquivRight (F := D.inclusion) (G_obj := fun B => D.liftObj B.obj)
    (fun A B => D.liftEquiv A B.obj) (fun _ _ _ f q => D.classify_comp f q)

/-- The unit, multiplication and monad laws come from the adjunction. -/
def lifting : CategoryTheory.Monad (PSh C) := D.adjunction.toMonad

theorem lifting_obj (A : PSh C) : D.lifting.obj A = D.liftObj A := rfl

/-- Partial elements of the terminal presheaf are observable truth values. -/
def truthEquiv (i : C) : D.Map (yoneda.obj i) (one C) ≃ {s : Sieve i // D.Open s} where
  toFun := D.truth
  invFun := D.ofTruth
  left_inv p := by exact Proofs.ofTruth_truth D p
  right_inv q := Subtype.ext ((truthGraph_domain q.val (𝟙 i)).trans Sieve.pullback_id)

/-- The identification of L1 with Σ is natural in the stage. -/
def liftingOne : D.lifting.obj (one C) ≅ D.sigma :=
  NatIso.ofComponents (fun i => (D.truthEquiv i.unop).toIso) (by
    intro i j f
    ext p : 3
    exact Subtype.ext (Proofs.truth_restrict D f.unop p))

end Silmaril.SSA.AssertionSigma.Dominance
