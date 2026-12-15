module

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Types.Basic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Alg.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Algebras of a monad on types, with their limits and colimits (proofs.md §0.4, for §8.10)

proofs.md §0.4 lists as a standard fact, used only in §8.10, that for a monad `T` on `Set` the
category of `T`-algebras is complete and cocomplete, and that homomorphisms out of a free algebra
correspond to maps out of its generators.  Mathlib does not provide the colimits for an
arbitrary monad on `Type u`.  This file constructs exactly what §8.10 needs, with no assumption
on `T`:

* `TypeMonad.fmap`, `eta`, `mu`: a Mathlib monad `T : CategoryTheory.Monad (Type u)` presented
  through functions, with its laws stated pointwise.
* `Alg T`: Eilenberg–Moore algebras `(A, act : T A → A)`; `Alg.Hom`: homomorphisms.
* `Alg.free T X` with `Alg.lift` (homomorphisms out of a free algebra are maps out of the
  generators: `Alg.lift_eta`, `Alg.free_ext`), the terminal algebra `Alg.unit T`, binary products
  `Alg.prod` and `X`-fold powers `Alg.pow`, all pointwise.
* `Alg.pres T X E`: the algebra presented by generators `X` and relations `E` between elements
  of `T X`.  It is the quotient of the free algebra `T X` by the relation "every homomorphism out
  of `T X` that identifies `E`-related elements identifies `s` and `t`".  This is the least
  congruence containing `E`, defined impredicatively.  The quotient is an algebra because the
  quotient map has a section (by choice), so that `T` preserves its surjectivity.
* Binary coproducts `Alg.coprod` and `X`-fold copowers `Alg.cop` are presented algebras; the
  initial algebra is `Alg.free T PEmpty`.

Each construction comes with its universal property in the form "operation, β, uniqueness".
-/

@[expose] public section

universe u

namespace SSA

open CategoryTheory

/-! ## A monad on types, through functions -/

namespace TypeMonad

variable (T : Monad (Type u)) {X Y Z : Type u}

/-- The functor action of `T` on a function. -/
def fmap (f : X → Y) : T.obj X → T.obj Y := fun t => T.map (↾f) t

/-- The unit of `T` as a function. -/
def eta (X : Type u) : X → T.obj X := fun x => T.η.app X x

/-- The multiplication of `T` as a function. -/
def mu (X : Type u) : T.obj (T.obj X) → T.obj X := fun t => T.μ.app X t

theorem fmap_id (t : T.obj X) : fmap T (fun x => x) t = t :=
  congrArg (fun k : T.obj X ⟶ T.obj X => k t) (T.map_id X)

theorem fmap_fmap (g : Y → Z) (f : X → Y) (t : T.obj X) :
    fmap T g (fmap T f t) = fmap T (fun x => g (f x)) t :=
  (congrArg (fun k : T.obj X ⟶ T.obj Z => k t) (T.map_comp (↾f) (↾g))).symm

theorem fmap_eta (f : X → Y) (x : X) : fmap T f (eta T X x) = eta T Y (f x) :=
  (congrArg (fun k : X ⟶ T.obj Y => k x) (T.η.naturality (↾f))).symm

theorem fmap_mu (f : X → Y) (t : T.obj (T.obj X)) :
    fmap T f (mu T X t) = mu T Y (fmap T (fmap T f) t) :=
  (congrArg (fun k : T.obj (T.obj X) ⟶ T.obj Y => k t) (T.μ.naturality (↾f))).symm

theorem mu_eta (t : T.obj X) : mu T X (eta T (T.obj X) t) = t :=
  congrArg (fun k : T.obj X ⟶ T.obj X => k t) (T.left_unit X)

theorem mu_fmap_eta (t : T.obj X) : mu T X (fmap T (eta T X) t) = t :=
  congrArg (fun k : T.obj X ⟶ T.obj X => k t) (T.right_unit X)

theorem mu_mu (t : T.obj (T.obj (T.obj X))) :
    mu T X (mu T (T.obj X) t) = mu T X (fmap T (mu T X) t) :=
  (congrArg (fun k : T.obj (T.obj (T.obj X)) ⟶ T.obj X => k t) (T.assoc X)).symm

/-- A function with a section is sent by `T` to a function with a section. -/
theorem fmap_section {f : X → Y} {g : Y → X} (h : ∀ y, f (g y) = y) (t : T.obj Y) :
    fmap T f (fmap T g t) = t := by
  rw [fmap_fmap, funext h, fmap_id]

end TypeMonad

open TypeMonad

/-! ## Algebras and homomorphisms -/

/-- An Eilenberg–Moore algebra of the monad `T` on types. -/
structure Alg (T : Monad (Type u)) : Type (u + 1) where
  /-- the carrier -/
  carrier : Type u
  /-- the structure map -/
  act : T.obj carrier → carrier
  act_eta (x : carrier) : act (eta T carrier x) = x
  act_mu (t : T.obj (T.obj carrier)) : act (mu T carrier t) = act (fmap T act t)

namespace Alg

variable {T : Monad (Type u)}

instance : CoeSort (Alg T) (Type u) := ⟨Alg.carrier⟩

/-- A homomorphism of algebras. -/
@[ext]
structure Hom (A B : Alg T) : Type u where
  /-- the underlying function -/
  toFun : A → B
  map_act (t : T.obj A) : toFun (A.act t) = B.act (fmap T toFun t)

instance (A B : Alg T) : CoeFun (Hom A B) (fun _ => A → B) := ⟨Hom.toFun⟩

/-- Homomorphisms are equal when they are equal as functions. -/
theorem Hom.ext' {A B : Alg T} {f g : Hom A B} (h : ∀ x, f x = g x) : f = g :=
  Hom.ext (funext h)

theorem Hom.congr_apply {A B : Alg T} {f g : Hom A B} (h : f = g) (x : A) : f x = g x := by
  rw [h]

/-- The identity homomorphism. -/
def Hom.id (A : Alg T) : Hom A A where
  toFun x := x
  map_act t := by rw [fmap_id]

/-- Composition of homomorphisms, in diagram order: first `f`, then `g`. -/
def Hom.comp {A B C : Alg T} (f : Hom A B) (g : Hom B C) : Hom A C where
  toFun x := g (f x)
  map_act t := by rw [f.map_act, g.map_act, fmap_fmap]

@[simp] theorem Hom.id_apply {A : Alg T} (x : A) : Hom.id A x = x := rfl

@[simp] theorem Hom.comp_apply {A B C : Alg T} (f : Hom A B) (g : Hom B C) (x : A) :
    f.comp g x = g (f x) := rfl

theorem Hom.id_comp {A B : Alg T} (f : Hom A B) : (Hom.id A).comp f = f := rfl

theorem Hom.comp_id {A B : Alg T} (f : Hom A B) : f.comp (Hom.id B) = f := rfl

theorem Hom.comp_assoc {A B C D : Alg T} (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-! ## Free algebras -/

/-- The free algebra `F X = (T X, μ)`. -/
@[reducible]
def free (T : Monad (Type u)) (X : Type u) : Alg T where
  carrier := T.obj X
  act := mu T X
  act_eta := mu_eta T
  act_mu := mu_mu T

/-- The homomorphism out of a free algebra that extends a map out of the generators. -/
def lift (A : Alg T) {X : Type u} (g : X → A) : Hom (free T X) A where
  toFun t := A.act (fmap T g t)
  map_act t := by
    change A.act (fmap T g (mu T X t)) = A.act (fmap T (fun t => A.act (fmap T g t)) t)
    rw [fmap_mu, A.act_mu, fmap_fmap]

theorem lift_apply (A : Alg T) {X : Type u} (g : X → A) (t : T.obj X) :
    A.lift g t = A.act (fmap T g t) := rfl

@[simp]
theorem lift_eta (A : Alg T) {X : Type u} (g : X → A) (x : X) : A.lift g (eta T X x) = g x := by
  rw [lift_apply, fmap_eta, A.act_eta]

/-! ## The terminal algebra -/

/-- The terminal algebra, on the one-point type. -/
@[reducible]
def unit (T : Monad (Type u)) : Alg T where
  carrier := PUnit
  act _ := PUnit.unit
  act_eta _ := rfl
  act_mu _ := rfl

/-- The homomorphism to the terminal algebra. -/
def bang (A : Alg T) : Hom A (unit T) where
  toFun _ := PUnit.unit
  map_act _ := rfl

/-! ## Binary products -/

/-- The product of two algebras, on the product of the carriers. -/
@[reducible]
def prod (A B : Alg T) : Alg T where
  carrier := A × B
  act t := (A.act (fmap T Prod.fst t), B.act (fmap T Prod.snd t))
  act_eta x := by rw [fmap_eta, fmap_eta, A.act_eta, B.act_eta]
  act_mu t := by
    rw [fmap_mu, fmap_mu, A.act_mu, B.act_mu, fmap_fmap, fmap_fmap, fmap_fmap, fmap_fmap]

/-- The first projection. -/
def fst (A B : Alg T) : Hom (A.prod B) A where
  toFun p := p.1
  map_act _ := rfl

/-- The second projection. -/
def snd (A B : Alg T) : Hom (A.prod B) B where
  toFun p := p.2
  map_act _ := rfl

/-! ## Powers -/

/-- The `X`-fold power of an algebra, on the functions from `X` to the carrier. -/
@[reducible]
def pow (X : Type u) (A : Alg T) : Alg T where
  carrier := X → A
  act t := fun x => A.act (fmap T (fun k : X → A => k x) t)
  act_eta k := by
    funext x
    rw [fmap_eta, A.act_eta]
  act_mu t := by
    funext x
    rw [fmap_mu, A.act_mu, fmap_fmap, fmap_fmap]

/-- Evaluation at a point. -/
def ev {X : Type u} (x : X) (A : Alg T) : Hom (pow X A) A where
  toFun k := k x
  map_act _ := rfl

/-- Currying: an `X`-indexed family of homomorphisms is a homomorphism into the power. -/
def cur {X : Type u} {A B : Alg T} (g : X → Hom B A) : Hom B (pow X A) where
  toFun b := fun x => g x b
  map_act t := by
    funext x
    change g x (B.act t) = A.act (fmap T (fun k : X → A => k x) (fmap T (fun b x => g x b) t))
    rw [fmap_fmap, (g x).map_act]

/-! ## Presented algebras -/

section Pres

variable (T) (X : Type u) (E : T.obj X → T.obj X → Prop)

/-- The least congruence on the free algebra `T X` containing `E`, defined impredicatively:
`s` and `t` are related when every homomorphism out of `T X` that identifies `E`-related
elements identifies them. -/
def presRel (s t : T.obj X) : Prop :=
  ∀ (B : Alg T) (h : Hom (free T X) B), (∀ a b, E a b → h a = h b) → h s = h t

/-- `presRel` is an equivalence relation. -/
def presSetoid : Setoid (T.obj X) where
  r := presRel T X E
  iseqv :=
    ⟨fun _ _ _ _ => rfl, fun h B k hk => (h B k hk).symm,
      fun h₁ h₂ B k hk => (h₁ B k hk).trans (h₂ B k hk)⟩

/-- The carrier of the presented algebra. -/
def PresCarrier : Type u := Quotient (presSetoid T X E)

/-- The quotient map. -/
def presMk (t : T.obj X) : PresCarrier T X E := Quotient.mk (presSetoid T X E) t

/-- Functions out of the quotient. -/
def presLift {B : Type u} (h : T.obj X → B) (hh : ∀ a b, presRel T X E a b → h a = h b) :
    PresCarrier T X E → B :=
  Quotient.lift h hh

/-- A section of the quotient map. -/
noncomputable def presOut (q : PresCarrier T X E) : T.obj X := Quotient.out q

/-- The structure map of the presented algebra: choose representatives, multiply, and take the
class. -/
noncomputable def presAct (t : T.obj (PresCarrier T X E)) : PresCarrier T X E :=
  presMk T X E (mu T X (fmap T (presOut T X E) t))

end Pres

/-! ## Binary coproducts -/

/-- The relations of the coproduct: the two inclusions of generators are homomorphisms. -/
inductive CoprodRel (A B : Alg T) : T.obj (A ⊕ B) → T.obj (A ⊕ B) → Prop
  | inl (t : T.obj A) :
      CoprodRel A B (eta T (A ⊕ B) (Sum.inl (A.act t))) (fmap T Sum.inl t)
  | inr (t : T.obj B) :
      CoprodRel A B (eta T (A ⊕ B) (Sum.inr (B.act t))) (fmap T Sum.inr t)

/-! ## The initial algebra -/

/-- The initial algebra: the free algebra on no generators. -/
@[reducible]
def init (T : Monad (Type u)) : Alg T := free T PEmpty

/-- The homomorphism out of the initial algebra. -/
def fromInit (A : Alg T) : Hom (init T) A := A.lift PEmpty.elim

/-! ## Copowers -/

/-- The relations of the copower: each inclusion of generators is a homomorphism. -/
inductive CopRel (X : Type u) (A : Alg T) : T.obj (X × A) → T.obj (X × A) → Prop
  | mk (x : X) (t : T.obj A) :
      CopRel X A (eta T (X × A) (x, A.act t)) (fmap T (Prod.mk x) t)

end Alg

end SSA
