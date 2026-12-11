module

public import Silmaril.Logic.Institution.AxiomFamily.Defs
public import Silmaril.Logic.Institution.Theoroidal
public import Mathlib.CategoryTheory.Limits.Preorder

@[expose] public section

namespace Silmaril.Logic.Institution.AxiomFamily

open CategoryTheory Limits

universe u v w m n

variable {Sign : Type u} [Category.{v} Sign] (I : Sign ⥤ Room.{w, m, n})
  {A B : AxiomFamily I} (S : Sign)

/-- Forget the proof of modeling the theory, retaining all underlying morphisms. -/
def forget (A : AxiomFamily I) : ((institution I A).obj S).Mod ⥤ (I.obj S).Mod :=
  ObjectProperty.ι (Theory.modelsProperty (I := I) ((I.obj S).closure (A.obj S)))

theorem models_axioms (M : ((institution I A).obj S).Mod) :
    (forget I S A).obj M ∈ (I.obj S).modelsOf (A.obj S) :=
  fun _ hp => M.property _ ((I.obj S).subset_closure _ hp)

/-- The component of the institution comorphism at a fixed signature. -/
def component (h : A ≤ B) : (institution I A).obj S ⟶ (institution I B).obj S :=
  (comorphism I h).ρ.app S

@[simp] theorem component_sen (h : A ≤ B) : (component I S h).sen = id :=
  congrArg Corridor.sen (I.map_id S)

theorem restrict_id (A : AxiomFamily I) :
    (component I S (le_refl A)).mod = 𝟭 ((institution I A).obj S).Mod :=
  congrArg Corridor.mod ((atSignature I S).map_id A)

/-- Restriction composes in the reverse order. -/
theorem restrict_comp {C : AxiomFamily I} (h : A ≤ B) (k : B ≤ C) :
    (component I S (h.trans k)).mod = (component I S k).mod ⋙ (component I S h).mod :=
  congrArg Corridor.mod ((atSignature I S).map_comp (homOfLE h) (homOfLE k))

/-- Equality of functors, hence restriction keeps both base objects and base arrows. -/
theorem restrict_forget (h : A ≤ B) :
    (component I S h).mod ⋙ forget I S A = forget I S B := by
  change forget I S B ⋙ (I.map (𝟙 S)).mod = forget I S B
  rw [I.map_id]
  rfl

theorem satisfaction (h : A ≤ B) (M : ((institution I B).obj S).Mod) (φ : (I.obj S).Sen) :
    ((institution I B).obj S).Sat M φ ↔
      ((institution I A).obj S).Sat ((component I S h).mod.obj M) φ := by
  have e := (component I S h).sat M φ
  rw [component_sen] at e
  exact e

/-- Consequence in an extension is exactly consequence relative to its axioms. -/
theorem entails_iff (A : AxiomFamily I) (Γ : Set (I.obj S).Sen) (φ : (I.obj S).Sen) :
    ((institution I A).obj S).Entails Γ φ ↔ (I.obj S).Entails (A.obj S ∪ Γ) φ :=
  ⟨fun h M hm => h (model I A S M (fun p hp => hm p (.inl hp))) (fun p hp => hm p (.inr hp)),
   fun h M hm => h ((forget I S A).obj M) (fun p hp => hp.elim (models_axioms I S M p) (hm p))⟩

/-- At the empty presentation the full subcategory contains every base model.
Removing or restoring the proof gives inverse natural transformations. -/
def emptyIso : I ≅ institution I ⊥ where
  hom := Theory.toEmpty I
  inv :=
    { app T :=
        { sen := id
          mod := ObjectProperty.lift _ (𝟭 (I.obj T).Mod)
            (fun M => (model I ⊥ T M (fun _ h => h.elim)).property)
          sat _ _ := Iff.rfl }
      naturality _ _ _ := Room.hom_ext rfl rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Initial in the order category of stable axiom sets. -/
def emptyInitial : IsInitial (⊥ : AxiomFamily I) :=
  Preorder.isInitialBot _

/-- Initial among institutions equipped with a specified comorphism from the empty
extension. Arrows in this category must commute with the specified comorphisms. -/
noncomputable def relativeInitial : IsInitial ((relativeFamily I).obj ⊥) := by
  change IsInitial (Under.mk ((family I).map (𝟙 ⊥)))
  rw [Functor.map_id]
  exact Under.mkIdInitial

end Silmaril.Logic.Institution.AxiomFamily
