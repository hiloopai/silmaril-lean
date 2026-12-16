module

public import Silmaril.SSA.IndexedProducts.Comparisons
public import Silmaril.SSA.IndexedProducts.Presentations

/-! # Mixed endpoints in a category with chosen products and coproducts -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts.Categorical

open CategoryTheory Limits

universe u v w

/-- Independent choices of indexed (co)products. -/
structure FiniteChoices (C : Type u) [Category.{v} C] where
  products : ∀ {n} (A : Fin n → C), LimitCone (Discrete.functor A)
  coproducts : ∀ {n} (A : Fin n → C), ColimitCocone (Discrete.functor A)

/-- The binary and nullary universal constructions used by the target. -/
structure BinaryChoices (C : Type u) [Category.{v} C] where
  one : C
  terminal : IsTerminal one
  zero : C
  initial : IsInitial zero
  products : ∀ X Y : C, LimitCone (pair X Y)
  coproducts : ∀ X Y : C, ColimitCocone (pair X Y)

variable {C : Type u} [Category.{v} C] {α : Type w} {p : Profile}

namespace BinaryChoices

variable (B : BinaryChoices C)

def algebra : Ty.Algebra C where
  unit := B.one
  empty := B.zero
  product X Y := (B.products X Y).cone.pt
  coprod X Y := (B.coproducts X Y).cocone.pt

def finite : FiniteChoices C where
  products A := ⟨fan B.one (fun X Y => (B.products X Y).cone) A,
    fanLimit B.terminal (fun X Y => (B.products X Y).isLimit) A⟩
  coproducts A := ⟨cofan B.zero (fun X Y => (B.coproducts X Y).cocone) A,
    cofanColimit B.initial (fun X Y => (B.coproducts X Y).isColimit) A⟩

end BinaryChoices

/-- The physical representation can depend on the spelling of a node. -/
abbrev Layout (p : Profile) (C : Type u) [Category.{v} C] :=
  ∀ {n}, Spelling p n → FiniteChoices C

def binaryLayout (B : BinaryChoices C) : Layout p C := fun _ => B.finite

def mixedLayout (B : BinaryChoices C) (L : FiniteChoices C) : Layout p C
  | _, .indexed _ => L
  | _, _ => B.finite

/-- Interpretation is functorial in the assignment of objects to atomic sorts. -/
def endpoint (L : Layout p C) : Shape p α → (α → C) ⥤ C
  | .atom a => Pi.eval _ a
  | .prod s a => Functor.pi' (fun i => endpoint L (a i)) ⋙ productFunctor (L s).products
  | .sum s a => Functor.pi' (fun i => endpoint L (a i)) ⋙ coproductFunctor (L s).coproducts

/-- Combine natural isomorphisms on the children and on their parent constructor. -/
def nodeIso {n : Nat} {D : Type*} [Category* D] {F G : Fin n → D ⥤ C}
    (e : ∀ i, F i ≅ G i) {H K : (Fin n → C) ⥤ C} (h : H ≅ K) :
    Functor.pi' F ⋙ H ≅ Functor.pi' G ⋙ K :=
  Functor.isoWhiskerRight (NatIso.pi' (F := Functor.pi' F) (G := Functor.pi' G) e) H ≪≫
    Functor.isoWhiskerLeft (Functor.pi' G) h

/-- Change all nested representations, including across alternating products and sums. -/
def endpointIso (L K : Layout p C) : ∀ t : Shape p α, endpoint L t ≅ endpoint K t
  | .atom _ => Iso.refl _
  | .prod s a =>
    nodeIso (fun i => endpointIso L K (a i)) (productComparison (L s).products (K s).products)
  | .sum s a =>
    nodeIso (fun i => endpointIso L K (a i)) (coproductComparison (L s).coproducts (K s).coproducts)

end Silmaril.SSA.IndexedProducts.Categorical
