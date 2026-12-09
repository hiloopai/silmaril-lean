module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.PackedNaturality.Thms
public import Mathlib.Order.Antisymmetrization

/-! # Posetal reflection of the arrow algebra

The LetCase refinement institution's models are ordered algebras with
**partially** ordered carriers; the hom order of an ordered region model is
only a preorder. Instead of quotienting the computation category, each carrier
of the arrow algebra is reflected to its posetal quotient:

- `PreorderedAlgebra Sig`: an algebra with a preorder on every carrier and
  monotone operations;
- `PreorderedAlgebra.reflection A`: the ordered algebra on the antisymmetrized
  carriers (the setoid of mutually `≤` elements), with the descended order and
  each operation descended through representatives;
- `PreorderedAlgebra.reduct f A`: the reduct along a signature morphism, with
  the pulled-back preorders;
- `OrderedRegionModel.preorderedAlgebra K`: the existing categorical LetCase
  algebra of typed arrows (`caseAlgebra`), preordered by the model's hom
  order; `OrderedRegionModel.reflectedAlgebra K`: its posetal reflection, for
  **every** ordered region model;
- `OrderedRegionModel.indiscrete K`: the same model with the indiscrete hom
  preorder (all arrows mutually `≤`), not antisymmetric as soon as some hom-set
  has two arrows.

This is the reflection of a model's own arrow algebra. It is not a
realization of arbitrary LetCase ordered algebras as categorical models.
-/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Metatheory.TheoryModel

universe u v w u' v'

/-- An algebra with a preorder on each carrier and monotone operations. -/
structure PreorderedAlgebra {I : Type u} (Sig : Logic.Metatheory.TheoryModel.Signature.{u, v} I) where
  toAlgebra : Logic.Metatheory.TheoryModel.Algebra.{u, v, w} Sig
  ord : ∀ i, Preorder (toAlgebra.Carrier i)
  mono : ∀ {i} (o : Sig.Op i) (a b : (j : Fin (Sig.arity o)) → toAlgebra.Carrier (Sig.argSort o j)),
    (∀ j, (ord _).le (a j) (b j)) → (ord i).le (toAlgebra.op o a) (toAlgebra.op o b)

namespace PreorderedAlgebra

variable {I : Type u} {Sig : Logic.Metatheory.TheoryModel.Signature.{u, v} I}

/-- The posetal quotient of a carrier: mutually `≤` elements identified. -/
abbrev Quot (A : PreorderedAlgebra.{u, v, w} Sig) (i : I) : Type w :=
  letI := A.ord i
  Antisymmetrization (A.toAlgebra.Carrier i) (· ≤ ·)

/-- The class of an element. -/
abbrev cls (A : PreorderedAlgebra.{u, v, w} Sig) {i : I} (x : A.toAlgebra.Carrier i) : A.Quot i :=
  letI := A.ord i
  toAntisymmetrization (· ≤ ·) x

/-- A chosen representative of a class. -/
noncomputable abbrev rep (A : PreorderedAlgebra.{u, v, w} Sig) {i : I} (x : A.Quot i) :
    A.toAlgebra.Carrier i :=
  letI := A.ord i
  ofAntisymmetrization (· ≤ ·) x

/-- **The posetal reflection**: antisymmetrized carriers, the descended order,
and each operation applied to representatives. -/
noncomputable def reflection (A : PreorderedAlgebra.{u, v, w} Sig) : OrderedAlgebra.{u, v, w} Sig where
  Carrier := A.Quot
  op o a := A.cls (A.toAlgebra.op o (fun j => A.rep (a j)))
  order i := letI := A.ord i; inferInstance
  monotone_op o a b h := by
    let _ := fun i => A.ord i
    exact A.mono o _ _ (fun j => ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr (h j))

/-- Casting along an equality of sorts preserves a family of preorders. -/
theorem castLe {J' : Type u'} {X : J' → Type w} (ord : ∀ i, Preorder (X i)) {i i' : J'} (e : i = i')
    {x y : X i} (h : (ord i).le x y) : (ord i').le (e ▸ x) (e ▸ y) := by
  subst e
  exact h

/-- The reduct along a signature morphism, with pulled-back preorders. -/
def reduct {J' : Type u'} {T : Logic.Metatheory.TheoryModel.Signature.{u', v'} J'} (f : Logic.Metatheory.TheoryModel.Signature.Hom Sig T)
    (A : PreorderedAlgebra.{u', v', w} T) : PreorderedAlgebra.{u, v, w} Sig where
  toAlgebra := Logic.Metatheory.TheoryModel.Algebra.reductObj f A.toAlgebra
  ord i := A.ord (f.sort i)
  mono o _ _ h := A.mono (f.op o) _ _ (fun j => castLe A.ord (f.argSort o j) (h (f.arg o j)))

end PreorderedAlgebra

section Models

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}
  {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- The categorical LetCase algebra of typed arrows, preordered by the hom order. -/
noncomputable def OrderedRegionModel.preorderedAlgebra (K : OrderedRegionModel J P) :
    PreorderedAlgebra.{0, 0, 0} (Refinement.casePSig P.Instr Γ₀).sig where
  toAlgebra := K.model.caseAlgebra
  ord _ := K.order.ord _ _
  mono o a b h := caseOperation_monotone K o a b h

/-- **The reflected arrow algebra of any ordered region model.** -/
noncomputable def OrderedRegionModel.reflectedAlgebra (K : OrderedRegionModel J P) :
    Logic.Metatheory.TheoryModel.OrderedAlgebra (Refinement.casePSig P.Instr Γ₀).sig :=
  K.preorderedAlgebra.reflection

/-- The indiscrete preorder on every hom-set. -/
@[instance_reducible] def indiscretePreorder (X Y : C) : Preorder (X ⟶ Y) where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- The indiscrete hom preorder: every two parallel arrows are mutually `≤`. -/
def indiscreteOrder : HomOrder C where
  ord := indiscretePreorder
  laws := letI := indiscretePreorder (C := C)
    ⟨by intros; trivial, by intros; trivial, by intros; trivial, by intros; trivial⟩

/-- The same model with the indiscrete hom preorder. -/
def OrderedRegionModel.indiscrete (K : OrderedRegionModel J P) : OrderedRegionModel J P :=
  ⟨K.model, indiscreteOrder⟩

end Models

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
