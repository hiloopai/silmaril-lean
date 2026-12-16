module

public import Silmaril.SSA.HeapLocal.Structural.Thms
public import Silmaril.SSA.HigherEEC.LinearConnectives
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Structural EEC† connectives in the separating heap algebra model

For a discrete external parameter B, the free algebra on B at the
empty footprint is a coproduct of B tensor units. The comparison works
for every stoup algebra, including algebras that are not free.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory Limits
open _root_.SSA (NomSepAlg)
open HeapSlice (Family Hom)
open HeapLocal (Store)
open HeapLocal.Algebra (Alg Free free adjunction one values literal indexed tensorAlg homAlg closedEquiv)

noncomputable section

variable {A H : Type} [DecidableEq A] [NomSepAlg A H] {B : Type}

/-- Select a discrete value at the empty footprint. -/
def pick (i : B) : Hom (HeapSlice.unit A H) (discrete B) :=
  ⟨fun _ => i, fun _ _ => rfl, fun _ => rfl⟩

/-- Pure context substitution on the empty footprint. -/
def changeData {C : Type} (r : B → C) : Hom (discrete (A := A) (W := H) B) (discrete C) :=
  ⟨r, fun _ _ => rfl, fun _ => rfl⟩

variable [Infinite A] [Store A H] {b : Bool}

theorem heapLimits (A H : Type) [DecidableEq A] [NomSepAlg A H] [Infinite A] [Store A H] (b : Bool) :
    HasLimitsOfSize.{0,0} (Alg A H b) :=
  has_limits_of_hasEqualizers_and_products

theorem heapColimits (A H : Type) [DecidableEq A] [NomSepAlg A H] [Infinite A] [Store A H] (b : Bool) :
    HasColimitsOfSize.{0,0} (Alg A H b) :=
  has_colimits_of_hasCoequalizers_and_coproducts

/-- The literals exhibit discrete free values as copies of the separating unit. -/
def literalColimit (b : Bool) (B : Type) :
    IsColimit (Cofan.mk (values A H b B) (fun i : B => literal i)) :=
  IsColimit.ofIsoColimit (colimit.isColimit (Discrete.functor (fun _ : B => one A H b)))
    (Cofan.ext (HeapLocal.Algebra.valuesIso B) (fun i => HeapLocal.Algebra.valuesIso_literal i))

variable (P Q : Alg A H b)

section LinearComparison

attribute [local instance] HeapLocal.Algebra.monoidal HeapLocal.Algebra.symmetric HeapLocal.Algebra.closed

/-- HeapLocal's bijection realizes the generic tensor universal property. -/
theorem branches_literal (B : Type) :
    Linear.branches (C := Alg A H b) literal (literalColimit b B) P Q = (indexed B P Q).symm := by
  apply Equiv.ext; intro f
  apply (indexed B P Q).injective
  exact (funext (Linear.inject_dispatch (C := Alg A H b) literal (literalColimit b B) f)).trans
    ((indexed B P Q).apply_symm_apply f).symm

theorem evaluate_literal (i : B) :
    Linear.evaluate (C := Alg A H b) literal Q i = HeapLocal.Algebra.project Q i := by
  rfl

end LinearComparison

/-- Structural computation judgments are exactly the equivariant empty-footprint
sections of the underlying linear wand, indexed by the discrete context. -/
def contextSections (B : Type) : (B → (P ⟶ Q)) ≃ Hom (discrete B) (homAlg P Q).A :=
  (indexed B P Q).symm.trans
    ((closedEquiv (values A H b B) P Q).trans ((adjunction A H b).homEquiv _ _))

/-- The closed linear map as a section at the empty footprint. -/
def linearPoint (f : P ⟶ Q) : Hom (HeapSlice.unit A H) (homAlg P Q).A :=
  (adjunction A H b).homEquiv _ _ (closedEquiv (one A H b) P Q ((HeapLocal.Algebra.leftUnit P).hom ≫ f))

/-- Free comparison followed by the family isomorphism for a discrete parameter. -/
def dataReturn (b : Bool) (B : Type) (X : Family A H) :
    tensorAlg (values A H b B) (Free b X) ≅ Free b (bundle X B) :=
  HeapLocal.Algebra.freeTensor b (discrete B) X ≪≫ (free A H b).mapIso (bundleIso B X)

end
end Silmaril.SSA.HigherEEC.Structural
