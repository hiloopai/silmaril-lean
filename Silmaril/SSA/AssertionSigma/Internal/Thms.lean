module

public import Silmaril.SSA.AssertionSigma.Internal.Defs
import Silmaril.Proofs.SSA.AssertionSigma.Internal

/-!
# Which maps between answer exponentials are Kleisli maps?

For an arbitrary presheaf dominance, an observable diagonal on the
output suffices. No bottom, complements, or join closure are required.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma.Dominance

open CategoryTheory MonoidalCategory Opposite

universe u

variable {C : Type u} [SmallCategory C] {D : Dominance C} {A B E U : PSh C}

theorem sat_ext {q r : U ⟶ D.power A}
    (h : ∀ (i : C) (u : U.obj (op i)) x, Sat q u x ↔ Sat r u x) : q = r :=
  Proofs.sat_ext h

/-- Truth agrees with the relational may reading even with parameters. -/
theorem sat_preimage (p : D.Map A B) (q : U ⟶ D.power B) {i : C} (u : U.obj (op i)) x :
    Sat (q ≫ p.preimage) u x ↔ ∃ y ∈ p.val i x, Sat q u y :=
  Proofs.sat_preimage p q u x

@[simp] theorem preimage_id (D : Dominance C) (A : PSh C) :
    (D.ofHom (𝟙 A)).preimage = 𝟙 _ := Proofs.preimage_id D A

theorem preimage_comp (p : D.Map A B) (r : D.Map B E) :
    (p.comp r).preimage = r.preimage ≫ p.preimage :=
  Proofs.preimage_comp p r

/-- Contravariant action of the open partial-map category on continuations. -/
def answerFunctor (D : Dominance C) : D.Partialᵒᵖ ⥤ PSh C where
  obj X := D.power X.unop.obj
  map f := Map.preimage f.unop
  map_id X := preimage_id D X.unop.obj
  map_comp f g := preimage_comp g.unop f.unop

theorem exists_intersection (q r : U ⟶ D.power A) : ∃ s, Intersection q r s :=
  Proofs.exists_intersection q r

theorem openDiagonal_all (B : PSh C) : (all C).OpenDiagonal B :=
  Proofs.openDiagonal_all B

/-- Necessity uses no separation hypothesis. -/
theorem preimage_laws (p : D.Map A B) :
    PreservesIndexedUnions p.preimage ∧ PreservesBinaryMeets p.preimage :=
  Proofs.preimage_laws p

/-- Nondeterministic representation by a unique observable relation. -/
theorem indexedUnions_iff_kernel (e : D.OpenDiagonal B) (t : D.power B ⟶ D.power A) :
    PreservesIndexedUnions t ↔ ∃! k, IsKernel t k :=
  Proofs.indexedUnions_iff_kernel e t

/-- With binary meets the kernel is functional, and its domain is open.
This is an iff for internal transformers on Σ-valued observations. -/
theorem internal_representation (e : D.OpenDiagonal B) (t : D.power B ⟶ D.power A) :
    PreservesIndexedUnions t ∧ PreservesBinaryMeets t ↔
      ∃! g : A ⟶ D.lifting.obj B, (D.decode g).preimage = t :=
  Proofs.internal_representation e t

/-- Refinement on all generalized continuations is graph inclusion. -/
theorem preimage_order (e : D.OpenDiagonal B) (p r : D.Map A B) :
    (∀ (i : C) (v : (D.power B).obj (op i)) x, Sat p.preimage v x → Sat r.preimage v x) ↔
      (∀ i x, p.val i x ⊆ r.val i x) :=
  Proofs.preimage_order e p r

theorem preimage_injective (e : D.OpenDiagonal B) :
    Function.Injective (Map.preimage (D := D) (A := A) (B := B)) :=
  Proofs.preimage_injective e

/-- In particular, constant presheaves have observable equality if falsity is open. -/
theorem openDiagonal_of_injective (empty : ∀ i, D.Open (⊥ : Sieve i))
    (mono : ∀ {i j : C} (f : j ⟶ i), Function.Injective (B.map f.op)) : D.OpenDiagonal B :=
  Proofs.openDiagonal_of_injective empty mono

/-- When only truth is observable, even parameterized observations cannot
distinguish different maps with the same source and target. -/
theorem total_power_subsingleton (A U : PSh C) : Subsingleton (U ⟶ (total C).power A) :=
  Proofs.total_power_subsingleton A U

end Silmaril.SSA.AssertionSigma.Dominance
