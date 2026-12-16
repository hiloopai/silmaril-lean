module

public import Silmaril.SSA.StrongIndexed.Thms
public import Silmaril.SSA.Krishnaswami.Cat.ModelProd.Thms

/-!
# Enriched algebras over a general value category

Neel Krishnaswami's *ssa-v2*, `notes/lambda-iter-and-eec.md` §5.4,
requires enrichment, powers and copowers outside Set. An `SSA.Model`
supplies these and the finite products and coproducts. Below we specify
how its ordinary objects and contextual arrows are interpreted in algebras.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model Distributive StrongMonad)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable (M : Model V) (T : StrongMonad V)

/-- Evaluate a family of enriched arrows on the underlying carrier C(I,P). -/
def evaluate {Γ : V} {P Q : Computation M} (w : Γ ⟶ M.hom P Q) :
    Γ ⊗ M.hom M.I P ⟶ M.hom M.I Q :=
  M.comp (snd _ _) (fst _ _ ≫ w)

/-- Algebra structures on the represented carriers. Contextual arrows
are algebra homomorphisms in their argument, using the given strength. -/
structure Actions where
  act (P : Computation M) : T.obj (M.hom M.I P) ⟶ M.hom M.I P
  unit (P : Computation M) : T.unit _ ≫ act P = 𝟙 _
  assoc (P : Computation M) : T.μ.app _ ≫ act P = T.map (act P) ≫ act P
  linear {Γ : V} {P Q : Computation M} (w : Γ ⟶ M.hom P Q) :
    Γ ◁ act P ≫ evaluate M w = T.str Γ _ ≫ T.map (evaluate M w) ≫ act Q

variable {M T}

/-- An actual Mathlib Eilenberg–Moore algebra. -/
@[implicit_reducible] def Actions.alg (H : Actions M T) (P : Computation M) :
    T.toMonad.Algebra where
  A := M.hom M.I P
  a := H.act P
  unit := H.unit P
  assoc := H.assoc P

/-- Ordinary fullness on arrows out of copowers and essential image containing the free algebras.
No identification of copowers with free algebras is assumed. -/
structure HasFree (H : Actions M T) : Prop where
  full {A : V} {Q : Computation M} (h : H.alg (freeObj M A) ⟶ H.alg Q) :
    ∃ f : freeObj M A ⟶ Q, post M f = h.f
  contains (A : V) : ∃ P, Nonempty (H.alg P ≅ T.toMonad.free.obj A)

/-- Extend the copower generators from the free algebra. -/
def comparison (H : Actions M T) (A : V) : T.toMonad.free.obj A ⟶ H.alg (freeObj M A) :=
  (T.toMonad.adj.homEquiv A _).symm (M.inn A M.I)

/-- Choose a terminal answer for the one-sided algebra model. -/
abbrev side (M : Model V) : Model V := { M with R := M.top }

/-- The computation category paired with its opposite, with units
`(I, top)` and `(top, I)`. -/
def double (M : Model V) := (side M).product (side M).dual

end Silmaril.SSA.StrongIndexed
