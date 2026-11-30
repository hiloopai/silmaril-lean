module

/-!
# Typed duoidal calculus

The tensor tag selects the sequential product `⋆` with unit `I` or the parallel
product `⊗` with unit `J`. Object expressions retain their parentheses and
units. Associators and unitors are arrows with explicit inverses.
-/

public section

namespace Silmaril.Calculi.Duoidal

universe u v

/-- The two monoidal structures. -/
inductive Tensor where
  | seq
  | par

inductive Obj (Atom : Type u) where
  | atom (a : Atom)
  | unit (t : Tensor)
  | tensor (t : Tensor) (A B : Obj Atom)

abbrev Obj.I {Atom : Type u} : Obj Atom := .unit .seq
abbrev Obj.J {Atom : Type u} : Obj Atom := .unit .par

scoped infixr:70 " ⋆ " => Obj.tensor Tensor.seq
scoped infixr:70 " ⊗ " => Obj.tensor Tensor.par

/-- Primitive arrows are indexed by their full source and target expressions. -/
structure Signature where
  Atom : Type u
  Arrow : Obj Atom → Obj Atom → Type v

inductive Term (S : Signature.{u, v}) : Obj S.Atom → Obj S.Atom → Type (max u v) where
  | gen {A B} (g : S.Arrow A B) : Term S A B
  | id (A) : Term S A A
  | comp {A B C} : Term S A B → Term S B C → Term S A C
  | tensor (t) {A B C D} :
      Term S A B → Term S C D → Term S (.tensor t A C) (.tensor t B D)
  | assoc (t) (A B C) : Term S (.tensor t (.tensor t A B) C) (.tensor t A (.tensor t B C))
  | assocInv (t) (A B C) : Term S (.tensor t A (.tensor t B C)) (.tensor t (.tensor t A B) C)
  | leftUnitor (t) (A) : Term S (.tensor t (.unit t) A) A
  | leftUnitorInv (t) (A) : Term S A (.tensor t (.unit t) A)
  | rightUnitor (t) (A) : Term S (.tensor t A (.unit t)) A
  | rightUnitorInv (t) (A) : Term S A (.tensor t A (.unit t))
  | chi (A B C D) : Term S ((A ⊗ B) ⋆ (C ⊗ D)) ((A ⋆ C) ⊗ (B ⋆ D))
  | mu : Term S (Obj.J ⋆ Obj.J) Obj.J
  | delta : Term S Obj.I (Obj.I ⊗ Obj.I)
  | u : Term S Obj.I Obj.J

scoped infixr:80 " ≫ " => Term.comp
scoped infixr:70 " ⋆ₘ " => Term.tensor Tensor.seq
scoped infixr:70 " ⊗ₘ " => Term.tensor Tensor.par

/-- Declared premises relate parallel terms over a fixed generator signature.
An interpretation checks the equations as equality and the refinements as hom order. -/
structure Context (S : Signature.{u, v}) where
  equation : ∀ {A B : Obj S.Atom}, Term S A B → Term S A B → Prop
  refinement : ∀ {A B : Obj S.Atom}, Term S A B → Term S A B → Prop

@[expose] def Context.empty (S : Signature.{u, v}) : Context S where
  equation := fun _ _ => False
  refinement := fun _ _ => False

open Term (assoc assocInv leftUnitor leftUnitorInv rightUnitor rightUnitorInv chi mu delta)
open Obj (I J)

variable {S : Signature.{u, v}}

/-- Equational consequence is a congruence on each typed hom.
The cross laws express a lax monoidal parallel tensor and parallel unit over
the sequential structure, with monoidal parallel associator and unitors. -/
inductive Eqv (Γ : Context S) : {A B : Obj S.Atom} → Term S A B → Term S A B → Prop where
  | premise {A B} {f g : Term S A B} : Γ.equation f g → Eqv Γ f g
  | refl {A B} (f : Term S A B) : Eqv Γ f f
  | symm {A B} {f g : Term S A B} : Eqv Γ f g → Eqv Γ g f
  | trans {A B} {f g h : Term S A B} : Eqv Γ f g → Eqv Γ g h → Eqv Γ f h
  | comp {A B C} {f f' : Term S A B} {g g' : Term S B C} :
      Eqv Γ f f' → Eqv Γ g g' → Eqv Γ (f ≫ g) (f' ≫ g')
  | tensor (t) {A B C D} {f f' : Term S A B} {g g' : Term S C D} :
      Eqv Γ f f' → Eqv Γ g g' → Eqv Γ (Term.tensor t f g) (Term.tensor t f' g')
  | id_comp {A B} (f : Term S A B) : Eqv Γ (Term.id A ≫ f) f
  | comp_id {A B} (f : Term S A B) : Eqv Γ (f ≫ Term.id B) f
  | comp_assoc {A B C D} (f : Term S A B) (g : Term S B C) (h : Term S C D) :
      Eqv Γ ((f ≫ g) ≫ h) (f ≫ g ≫ h)
  | tensor_id (t) (A B) :
      Eqv Γ (Term.tensor t (Term.id A) (Term.id B)) (Term.id (.tensor t A B))
  | tensor_comp (t) {A B C D E F}
      (f : Term S A B) (g : Term S B C) (h : Term S D E) (k : Term S E F) :
      Eqv Γ (Term.tensor t (f ≫ g) (h ≫ k)) (Term.tensor t f h ≫ Term.tensor t g k)
  | assoc_natural (t) {A A' B B' C C'}
      (f : Term S A A') (g : Term S B B') (h : Term S C C') :
      Eqv Γ (Term.tensor t (Term.tensor t f g) h ≫ assoc t A' B' C')
        (assoc t A B C ≫ Term.tensor t f (Term.tensor t g h))
  | leftUnitor_natural (t) {A B} (f : Term S A B) :
      Eqv Γ (Term.tensor t (Term.id (.unit t)) f ≫ leftUnitor t B) (leftUnitor t A ≫ f)
  | rightUnitor_natural (t) {A B} (f : Term S A B) :
      Eqv Γ (Term.tensor t f (Term.id (.unit t)) ≫ rightUnitor t B) (rightUnitor t A ≫ f)
  | assoc_hom_inv (t) (A B C) :
      Eqv Γ (assoc t A B C ≫ assocInv t A B C) (Term.id (.tensor t (.tensor t A B) C))
  | assoc_inv_hom (t) (A B C) :
      Eqv Γ (assocInv t A B C ≫ assoc t A B C) (Term.id (.tensor t A (.tensor t B C)))
  | leftUnitor_hom_inv (t) (A) :
      Eqv Γ (leftUnitor t A ≫ leftUnitorInv t A) (Term.id (.tensor t (.unit t) A))
  | leftUnitor_inv_hom (t) (A) :
      Eqv Γ (leftUnitorInv t A ≫ leftUnitor t A) (Term.id A)
  | rightUnitor_hom_inv (t) (A) :
      Eqv Γ (rightUnitor t A ≫ rightUnitorInv t A) (Term.id (.tensor t A (.unit t)))
  | rightUnitor_inv_hom (t) (A) :
      Eqv Γ (rightUnitorInv t A ≫ rightUnitor t A) (Term.id A)
  | triangle (t) (A B) :
      Eqv Γ (assoc t A (.unit t) B ≫ Term.tensor t (Term.id A) (leftUnitor t B))
        (Term.tensor t (rightUnitor t A) (Term.id B))
  | pentagon (t) (A B C D) :
      Eqv Γ (assoc t (.tensor t A B) C D ≫ assoc t A B (.tensor t C D))
        (Term.tensor t (assoc t A B C) (Term.id D) ≫ assoc t A (.tensor t B C) D ≫
          Term.tensor t (Term.id A) (assoc t B C D))
  -- Lax monoidality of the parallel tensor.
  | chi_natural {A A' B B' C C' D D'}
      (f : Term S A A') (g : Term S B B') (h : Term S C C') (k : Term S D D') :
      Eqv Γ (((f ⊗ₘ g) ⋆ₘ (h ⊗ₘ k)) ≫ chi A' B' C' D')
        (chi A B C D ≫ ((f ⋆ₘ h) ⊗ₘ (g ⋆ₘ k)))
  | chi_assoc (A B C D E F) :
      Eqv Γ ((chi A B C D ⋆ₘ Term.id (E ⊗ F)) ≫ chi (A ⋆ C) (B ⋆ D) E F ≫
          (assoc .seq A C E ⊗ₘ assoc .seq B D F))
        (assoc .seq (A ⊗ B) (C ⊗ D) (E ⊗ F) ≫ (Term.id (A ⊗ B) ⋆ₘ chi C D E F) ≫
          chi A B (C ⋆ E) (D ⋆ F))
  | chi_leftUnit (A B) :
      Eqv Γ ((delta ⋆ₘ Term.id (A ⊗ B)) ≫ chi I I A B ≫
          (leftUnitor .seq A ⊗ₘ leftUnitor .seq B))
        (leftUnitor .seq (A ⊗ B))
  | chi_rightUnit (A B) :
      Eqv Γ ((Term.id (A ⊗ B) ⋆ₘ delta) ≫ chi A B I I ≫
          (rightUnitor .seq A ⊗ₘ rightUnitor .seq B))
        (rightUnitor .seq (A ⊗ B))
  -- Lax monoidality of the constant parallel unit.
  | mu_assoc :
      Eqv Γ ((mu ⋆ₘ Term.id J) ≫ mu) (assoc .seq J J J ≫ (Term.id J ⋆ₘ mu) ≫ mu)
  | mu_leftUnit : Eqv Γ ((Term.u ⋆ₘ Term.id J) ≫ mu) (leftUnitor .seq J)
  | mu_rightUnit : Eqv Γ ((Term.id J ⋆ₘ Term.u) ≫ mu) (rightUnitor .seq J)
  -- The parallel associator and unitors are monoidal natural transformations.
  | par_assoc_binary (A B C D E F) :
      Eqv Γ (chi (A ⊗ B) C (D ⊗ E) F ≫ (chi A B D E ⊗ₘ Term.id (C ⋆ F)) ≫
          assoc .par (A ⋆ D) (B ⋆ E) (C ⋆ F))
        ((assoc .par A B C ⋆ₘ assoc .par D E F) ≫ chi A (B ⊗ C) D (E ⊗ F) ≫
          (Term.id (A ⋆ D) ⊗ₘ chi B C E F))
  | par_assoc_nullary :
      Eqv Γ (delta ≫ (delta ⊗ₘ Term.id I) ≫ assoc .par I I I)
        (delta ≫ (Term.id I ⊗ₘ delta))
  | par_leftUnitor_binary (A B) :
      Eqv Γ (chi J A J B ≫ (mu ⊗ₘ Term.id (A ⋆ B)) ≫ leftUnitor .par (A ⋆ B))
        (leftUnitor .par A ⋆ₘ leftUnitor .par B)
  | par_leftUnitor_nullary :
      Eqv Γ (delta ≫ (Term.u ⊗ₘ Term.id I) ≫ leftUnitor .par I) (Term.id I)
  | par_rightUnitor_binary (A B) :
      Eqv Γ (chi A J B J ≫ (Term.id (A ⋆ B) ⊗ₘ mu) ≫ rightUnitor .par (A ⋆ B))
        (rightUnitor .par A ⋆ₘ rightUnitor .par B)
  | par_rightUnitor_nullary :
      Eqv Γ (delta ≫ (Term.id I ⊗ₘ Term.u) ≫ rightUnitor .par I) (Term.id I)

/-- Directed refinement on each syntactic hom. Reflexivity follows from
`of_eqv` and `Eqv.refl`. Mutual refinement can use the directed premises,
whereas `Eqv` uses the equational premises. -/
inductive Refines (Γ : Context S) : {A B : Obj S.Atom} → Term S A B → Term S A B → Prop where
  | premise {A B} {f g : Term S A B} : Γ.refinement f g → Refines Γ f g
  | of_eqv {A B} {f g : Term S A B} : Eqv Γ f g → Refines Γ f g
  | trans {A B} {f g h : Term S A B} : Refines Γ f g → Refines Γ g h → Refines Γ f h
  | comp {A B C} {f f' : Term S A B} {g g' : Term S B C} :
      Refines Γ f f' → Refines Γ g g' → Refines Γ (f ≫ g) (f' ≫ g')
  | tensor (t) {A B C D} {f f' : Term S A B} {g g' : Term S C D} :
      Refines Γ f f' → Refines Γ g g' → Refines Γ (Term.tensor t f g) (Term.tensor t f' g')

theorem Refines.refl (Γ : Context S) {A B : Obj S.Atom} (f : Term S A B) : Refines Γ f f :=
  .of_eqv (.refl f)

end Silmaril.Calculi.Duoidal
