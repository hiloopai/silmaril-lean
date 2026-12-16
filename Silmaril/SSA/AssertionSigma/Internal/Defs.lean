module

public import Silmaril.SSA.AssertionSigma.Stages.Thms
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# Internal predicate transformers

Neel Krishnaswami, *SSA v2*, `notes/lab-sigma.md` §§3, 4.2, 8.4.
Here continuations may depend on any parameter presheaf.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory MonoidalCategory Opposite

universe u

variable {C : Type u} [SmallCategory C] (D : Dominance C)

/-- The presheaf exponential Σ^A. -/
abbrev power (A : PSh C) := A.functorHom D.sigma

/-- Observations parameterized by U, as partial maps to the terminal object. -/
def contextual (A U : PSh C) : (U ⟶ D.power A) ≃ D.Map (A ⊗ U) (one C) :=
  ((FunctorToTypes.functorHomEquiv A U D.sigma).trans
    (Iso.homCongr (Iso.refl _) D.liftingOne.symm)).trans (D.liftEquiv _ _).symm

variable {D} {A B U V : PSh C}

/-- Truth of a parameterized observation at the current stage. -/
def Sat (q : U ⟶ D.power A) {i : C} (v : U.obj (op i)) (x : A.obj (op i)) : Prop :=
  PUnit.unit ∈ (D.contextual A U q).val i (x, v)

/-- The union in each fibre of an indexing map, whenever the resulting test is open. -/
def IndexedUnion (j : U ⟶ V) (q : U ⟶ D.power A) (s : V ⟶ D.power A) : Prop :=
  ∀ (i : C) (v : V.obj (op i)) x, Sat s v x ↔ ∃ u, j.app (op i) u = v ∧ Sat q u x

def PreservesIndexedUnions (t : D.power B ⟶ D.power A) : Prop :=
  ∀ ⦃U V : PSh C⦄ (j : U ⟶ V) (q : U ⟶ D.power B) (s : V ⟶ D.power B),
    IndexedUnion j q s → IndexedUnion j (q ≫ t) (s ≫ t)

def Intersection (p q s : U ⟶ D.power A) : Prop :=
  ∀ (i : C) (v : U.obj (op i)) x, Sat s v x ↔ Sat p v x ∧ Sat q v x

/-- Preservation of binary meets in context. Preservation of truth would force totality. -/
def PreservesBinaryMeets (t : D.power B ⟶ D.power A) : Prop :=
  ∀ ⦃U : PSh C⦄ (p q s : U ⟶ D.power B),
    Intersection p q s → Intersection (p ≫ t) (q ≫ t) (s ≫ t)

/-- Equality of two elements of B is observable. No choice of global points is required. -/
def OpenDiagonal (D : Dominance C) (B : PSh C) : Prop :=
  {z : Points (B ⊗ B) | z.2.1 = z.2.2} ∈ D.tests (B ⊗ B)

/-- Keep the parameter unchanged through an open partial map. -/
def Map.withParam (p : D.Map A B) (U : PSh C) : D.Map (A ⊗ U) (B ⊗ U) where
  val i z := {w | w.1 ∈ p.val i z.1 ∧ w.2 = z.2}
  single a b := Prod.ext (p.single a.1 b.1) (a.2.trans b.2.symm)
  restrict f _ _ h := ⟨p.restrict f h.1, congrArg (U.map f.op) h.2⟩
  domain_open z := by
    convert p.domain_open z.1 using 1
    ext j f
    exact ⟨fun ⟨w, h, _⟩ => ⟨w.1, h⟩, fun ⟨y, h⟩ => ⟨(y, U.map f.op z.2), h, rfl⟩⟩

/-- Internal inverse image, obtained by threading the test through the graph
and evaluating it on the result. -/
def Map.preimage (p : D.Map A B) : D.power B ⟶ D.power A :=
  (D.contextual A _).symm ((p.withParam _).comp (D.contextual B _ (𝟙 _)))

theorem sat_precomp (j : U ⟶ V) (q : V ⟶ D.power A) {i : C} (u : U.obj (op i)) x :
    Sat (j ≫ q) u x ↔ Sat q (j.app (op i) u) x := Iff.rfl

theorem sat_restrict (q : U ⟶ D.power A) {i k : C} (f : k ⟶ i) {v x} (h : Sat q v x) :
    Sat q (U.map f.op v) (A.map f.op x) :=
  (D.contextual A U q).restrict f h

/-- An observable relation on A and B, acting on all parameterized tests. -/
def IsKernel (t : D.power B ⟶ D.power A) (k : B ⟶ D.power A) : Prop :=
  ∀ ⦃U : PSh C⦄ (q : U ⟶ D.power B) (i : C) (u : U.obj (op i)) x,
    Sat (q ≫ t) u x ↔ ∃ y, Sat k y x ∧ Sat q u y

end Silmaril.SSA.AssertionSigma.Dominance
