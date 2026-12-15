module

public import Mathlib.CategoryTheory.Monad.Basic
public import Silmaril.SSA.Krishnaswami.Cat.Distributive.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/ElgotMonad.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Strong monads and strong Elgot monads (proofs.md §1.8)

* `StrongMonad V`: a strong monad on a monoidal category `V`.  The presentation is Mathlib's
  `CategoryTheory.Monad` (endofunctor, unit `η`, multiplication `μ`) together with a (left)
  strength `str Δ X : Δ ⊗ T X ⟶ T (Δ ⊗ X)` and the five textbook axioms of a strength
  (Kock; Moggi, *Notions of computation and monads*, Def. 3.2): naturality in both arguments,
  compatibility with the left unitor and the associator of `V`, and compatibility with `η` and
  `μ`.  Nothing else is assumed.  The Kleisli extension `ext f = T f ≫ μ` is *derived*, and so
  are the laws it satisfies: the monad laws in Kleisli form, and the compatibility of the
  strength with Kleisli extension (`StrongMonad.whiskerLeft_ext_str`).
* `StrongMonad.ret v = v ≫ η` and `StrongMonad.bind f g = ⟨id, f⟩ ≫ str ≫ g*`: pure maps as
  computations, and sequencing in a context.  These are definitions only; the laws of sequencing
  are those of the indexed Freyd category `StrongMonad.toIndexedFreyd` of
  `SSA/Cat/MonadFreyd.lean`, of which `ret` and `bind` are the operations `pure` and `bind`.
* `StrongElgotMonad V` (Definition 1.8): a strong monad on a distributive category with a dagger
  operator `f : X ⟶ T (Y ⊕ₒ X) ↦ f† : X ⟶ T Y` subject to the axioms fixpoint, naturality,
  codiagonal, uniformity and strength, stated exactly as in proofs.md §1.8.  The distributivity
  map `δ : Δ ⊗ (Y ⊕ₒ X) ⟶ (Δ ⊗ Y) ⊕ₒ (Δ ⊗ X)` of the strength axiom is `Distributive.distl`, the
  copairing in context `Δ` of the two injections; it is an isomorphism (`Distributive.distlIso`).
* `StrongElgotMonad.hat g`: the loop body `ĝ` that carries the context along; iteration in a
  context is `ĝ†`.

This file contains no proof about sequencing or iteration in a context.  That a strong (Elgot)
monad gives an (Elgot) Freyd category, and hence an indexed one (proofs.md §1.9), is in
`SSA/Cat/MonadFreyd.lean`; the laws (R), (F1)–(F5), (E1)–(E4) are obtained there from the general
result for Freyd categories (`SSA/Cat/FreydToIndexed.lean`, proofs.md §1.4–§1.6).
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ## Strong monads -/

/-- A strong monad on a monoidal category: a monad `T` (Mathlib's `CategoryTheory.Monad`) with a
left strength `str Δ X : Δ ⊗ T X ⟶ T (Δ ⊗ X)`, natural in `Δ` and `X` and compatible with the
left unitor, the associator, the unit and the multiplication. -/
structure StrongMonad (V : Type u) [Category.{v} V] [MonoidalCategory V] extends Monad V where
  /-- the strength `τ : Δ ⊗ T X ⟶ T (Δ ⊗ X)` -/
  str (Δ X : V) : Δ ⊗ toFunctor.obj X ⟶ toFunctor.obj (Δ ⊗ X)
  /-- the strength is natural in both arguments -/
  str_naturality {Δ Δ' X X' : V} (u : Δ ⟶ Δ') (f : X ⟶ X') :
    (u ⊗ₘ toFunctor.map f) ≫ str Δ' X' = str Δ X ≫ toFunctor.map (u ⊗ₘ f)
  /-- the strength at the unit object is trivial -/
  str_leftUnitor (X : V) :
    str (𝟙_ V) X ≫ toFunctor.map (λ_ X).hom = (λ_ (toFunctor.obj X)).hom
  /-- the strength at a tensor product is the composite of two strengths -/
  str_associator (A B X : V) :
    str (A ⊗ B) X ≫ toFunctor.map (α_ A B X).hom =
      (α_ A B (toFunctor.obj X)).hom ≫ A ◁ str B X ≫ str A (B ⊗ X)
  /-- the strength commutes with the unit -/
  str_eta (Δ X : V) : Δ ◁ η.app X ≫ str Δ X = η.app (Δ ⊗ X)
  /-- the strength commutes with the multiplication -/
  str_mu (Δ X : V) :
    Δ ◁ μ.app X ≫ str Δ X =
      str Δ (toFunctor.obj X) ≫ toFunctor.map (str Δ X) ≫ μ.app (Δ ⊗ X)

namespace StrongMonad

section Monoidal

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] (T : StrongMonad V)

/-- The unit `η : X ⟶ T X`. -/
def unit (X : V) : X ⟶ T.obj X := T.η.app X

/-- Kleisli extension: `ext f = T f ≫ μ`, written `f*` in proofs.md. -/
def ext {X Y : V} (f : X ⟶ T.obj Y) : T.obj X ⟶ T.obj Y := T.map f ≫ T.μ.app Y

/-- The unit is natural. -/
@[reassoc]
theorem unit_map {X Y : V} (f : X ⟶ Y) : T.unit X ≫ T.map f = f ≫ T.unit Y :=
  (T.η.naturality f).symm

@[reassoc (attr := simp)]
theorem unit_ext {X Y : V} (f : X ⟶ T.obj Y) : T.unit X ≫ T.ext f = f := by
  rw [ext, unit_map_assoc, unit, T.left_unit]
  exact Category.comp_id f

@[simp]
theorem ext_unit (X : V) : T.ext (T.unit X) = 𝟙 (T.obj X) := T.right_unit X

@[reassoc (attr := simp)]
theorem ext_ext {X Y Z : V} (f : X ⟶ T.obj Y) (g : Y ⟶ T.obj Z) :
    T.ext f ≫ T.ext g = T.ext (f ≫ T.ext g) := by
  simp only [ext, Functor.map_comp, Category.assoc, T.assoc]
  rw [T.mu_naturality_assoc]

/-- The functor action in terms of Kleisli extension. -/
theorem map_eq_ext {X Y : V} (w : X ⟶ Y) : T.map w = T.ext (w ≫ T.unit Y) := by
  rw [ext, Functor.map_comp, Category.assoc, unit, T.right_unit]
  exact (Category.comp_id _).symm

/-- The strength is natural in the parameter. -/
@[reassoc]
theorem whiskerRight_str {Δ Δ' : V} (u : Δ ⟶ Δ') (X : V) :
    u ▷ T.obj X ≫ T.str Δ' X = T.str Δ X ≫ T.map (u ▷ X) := by
  have h := T.str_naturality u (𝟙 X)
  simpa using h

/-- The strength is natural in the value. -/
@[reassoc]
theorem whiskerLeft_map_str (Δ : V) {X X' : V} (f : X ⟶ X') :
    Δ ◁ T.map f ≫ T.str Δ X' = T.str Δ X ≫ T.map (Δ ◁ f) := by
  have h := T.str_naturality (𝟙 Δ) f
  simpa using h

/-- The strength commutes with the unit. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_unit_str (Δ X : V) : Δ ◁ T.unit X ≫ T.str Δ X = T.unit (Δ ⊗ X) :=
  T.str_eta Δ X

/-- The strength commutes with Kleisli extension: the strength axiom of a strong Kleisli
triple. -/
@[reassoc]
theorem whiskerLeft_ext_str (Δ : V) {X Y : V} (f : X ⟶ T.obj Y) :
    Δ ◁ T.ext f ≫ T.str Δ Y = T.str Δ X ≫ T.ext (Δ ◁ f ≫ T.str Δ Y) := by
  rw [ext, MonoidalCategory.whiskerLeft_comp, Category.assoc, T.str_mu,
    T.whiskerLeft_map_str_assoc, ext, Functor.map_comp, Category.assoc]

end Monoidal

section Cartesian

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] (T : StrongMonad V)

/-! ### Sequencing and pure maps as computations -/

/-- Sequencing in a context: `bind f g = ⟨id, f⟩ ≫ τ ≫ g*`, the map
`γ ↦ do a ← f(γ); g(γ, a)`. -/
def bind {Δ A B : V} (f : Δ ⟶ T.obj A) (g : Δ ⊗ A ⟶ T.obj B) : Δ ⟶ T.obj B :=
  lift (𝟙 Δ) f ≫ T.str Δ A ≫ T.ext g

/-- A pure map as a computation: `ret v = v ≫ η`, written `⌈v⌉` in proofs.md. -/
def ret {Δ A : V} (v : Δ ⟶ A) : Δ ⟶ T.obj A := v ≫ T.unit A

theorem unit_eq_ret (A : V) : T.unit A = T.ret (𝟙 A) := (Category.id_comp _).symm

@[reassoc]
theorem comp_ret {Δ' Δ A : V} (u : Δ' ⟶ Δ) (v : Δ ⟶ A) : u ≫ T.ret v = T.ret (u ≫ v) :=
  (Category.assoc u v _).symm

@[reassoc]
theorem ret_ext {Δ A B : V} (v : Δ ⟶ A) (g : A ⟶ T.obj B) : T.ret v ≫ T.ext g = v ≫ g := by
  rw [ret, Category.assoc, unit_ext]

end Cartesian

end StrongMonad

/-! ## Strong Elgot monads (proofs.md §1.8) -/

open Distributive in
/-- A strong Elgot monad on a distributive category (proofs.md, Definition 1.8): a strong monad
with a dagger operator `f : X ⟶ T (Y ⊕ₒ X) ↦ f† : X ⟶ T Y` satisfying the axioms fixpoint,
naturality, codiagonal, uniformity and strength. -/
structure StrongElgotMonad (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V]
    [Distributive V] extends StrongMonad V where
  /-- the dagger operator, `f†` -/
  dagger {X Y : V} (f : X ⟶ toFunctor.obj (Y ⊕ₒ X)) : X ⟶ toFunctor.obj Y
  /-- fixpoint: `f† = f ; [η, f†]*` -/
  fixpoint {X Y : V} (f : X ⟶ toFunctor.obj (Y ⊕ₒ X)) :
    dagger f = f ≫ toStrongMonad.ext (desc (toStrongMonad.unit Y) (dagger f))
  /-- naturality: `f† ; g* = (f ; [g ; T inl, inr ; η]*)†` -/
  naturality {X Y Z : V} (f : X ⟶ toFunctor.obj (Y ⊕ₒ X)) (g : Y ⟶ toFunctor.obj Z) :
    dagger f ≫ toStrongMonad.ext g =
      dagger (f ≫ toStrongMonad.ext
        (desc (g ≫ toFunctor.map (inl Z X)) (inr Z X ≫ toStrongMonad.unit (Z ⊕ₒ X))))
  /-- codiagonal: `(f ; T[id, inr])† = (f†)†` -/
  codiagonal {X Y : V} (f : X ⟶ toFunctor.obj ((Y ⊕ₒ X) ⊕ₒ X)) :
    dagger (f ≫ toFunctor.map (desc (𝟙 (Y ⊕ₒ X)) (inr Y X))) = dagger (dagger f)
  /-- uniformity: if `f ; T(id + h) = h ; g` then `f† = h ; g†` -/
  uniformity {X Y Z : V} (f : X ⟶ toFunctor.obj (Y ⊕ₒ X)) (g : Z ⟶ toFunctor.obj (Y ⊕ₒ Z))
    (h : X ⟶ Z) (hyp : f ≫ toFunctor.map (desc (inl Y Z) (h ≫ inr Y Z)) = h ≫ g) :
    dagger f = h ≫ dagger g
  /-- strength: `(id × f†) ; τ = ((id × f) ; τ ; T δ)†` -/
  strength (Δ : V) {X Y : V} (f : X ⟶ toFunctor.obj (Y ⊕ₒ X)) :
    Δ ◁ dagger f ≫ str Δ Y = dagger (Δ ◁ f ≫ str Δ (Y ⊕ₒ X) ≫ toFunctor.map (distl Δ Y X))

namespace StrongElgotMonad

open Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

variable (T : StrongElgotMonad V) {Δ Δ' A A' B C : V}

/-- The loop body `ĝ` of proofs.md §1.5 and §1.9: run `g` and, on `inr a'`, pair the new state
with the parameter.
`ĝ(γ, a) = do z ← g(γ, a); case z {inl b ↦ η(inl b); inr a' ↦ η(inr (γ, a'))}`.
Iteration in a context is `g‡ = ĝ†` (`StrongElgotMonad.toIndexedElgotFreyd_iter`). -/
def hat (g : Δ ⊗ A ⟶ T.obj (B ⊕ₒ A)) : Δ ⊗ A ⟶ T.obj (B ⊕ₒ (Δ ⊗ A)) :=
  T.bind g (T.ret (case (snd (Δ ⊗ A) B ≫ inl B (Δ ⊗ A)) (fst Δ A ▷ A ≫ inr B (Δ ⊗ A))))

end StrongElgotMonad

end SSA
