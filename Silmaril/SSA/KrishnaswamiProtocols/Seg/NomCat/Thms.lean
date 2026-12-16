module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Silmaril.SSA.Krishnaswami.Cat.Distributive.Thms
public import Silmaril.SSA.Krishnaswami.Nom.Support.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/NomCat.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# The category of nominal sets (notes/concurrent/bridge.md 2.1, (B1c))

* `NomCat 𝔸`: a nominal set over the names `𝔸`, bundled: a type with a nominal structure.
* A map is an equivariant function (`NomCat.Hom`); they form a category.
* It is cartesian: `PUnit` with the trivial action is terminal, and the product of the types
  with the action on each side is the product.  The monoidal structure is the one by chosen
  products, with `X ⊗ Y` the product type by definition.
* It is distributive (`Cat/Distributive.lean`): `PEmpty` is initial and the sum of the types is
  the coproduct, in every context.
* `NomCat.fst_apply`, …, `NomCat.case_apply`: the structure maps at a point, each by `rfl`.

A map is determined by its function (`NomCat.hom_ext`), so each law is the law of the category
of types.

The file is here, beside the complete Elgot monads on nominal sets (`Seg/Elgot.lean`), which are
its use (`Seg/ElgotFreyd.lean`): a file of `Nom/` imports no category.
-/

@[expose] public section

universe a u

namespace SSA

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Nom

/-- A nominal set over the names `𝔸`, bundled. -/
structure NomCat (𝔸 : Type a) [DecidableEq 𝔸] where
  /-- the elements -/
  carrier : Type u
  /-- the action of the permutations, and finite supports -/
  [str : Nominal 𝔸 carrier]

namespace NomCat

variable {𝔸 : Type a} [DecidableEq 𝔸]

instance : CoeSort (NomCat.{a, u} 𝔸) (Type u) := ⟨carrier⟩

instance (X : NomCat.{a, u} 𝔸) : Nominal 𝔸 X.carrier := X.str

/-- The nominal set of a type with a nominal structure. -/
abbrev of (X : Type u) [Nominal 𝔸 X] : NomCat.{a, u} 𝔸 := ⟨X⟩

/-- An equivariant function. -/
structure Hom (X Y : NomCat.{a, u} 𝔸) where
  /-- the function -/
  toFun : X.carrier → Y.carrier
  /-- it is equivariant -/
  smul' : ∀ (π : FinPerm 𝔸) (x : X.carrier), toFun (π • x) = π • toFun x

instance : Category (NomCat.{a, u} 𝔸) where
  Hom := Hom
  id X := ⟨fun x => x, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.toFun (f.toFun x), fun π x => by rw [f.smul', g.smul']⟩

/-- A map is determined by its function. -/
theorem hom_ext {X Y : NomCat.{a, u} 𝔸} {f g : X ⟶ Y} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g
  congr
  exact funext h

/-- An equivariant function as a map. -/
abbrev mk' {X Y : NomCat.{a, u} 𝔸} (f : X.carrier → Y.carrier)
    (h : ∀ (π : FinPerm 𝔸) (x : X.carrier), f (π • x) = π • f x) : X ⟶ Y :=
  Hom.mk f h

@[simp] theorem id_apply (X : NomCat.{a, u} 𝔸) (x : X.carrier) : (𝟙 X : X ⟶ X).toFun x = x := rfl

@[simp] theorem comp_apply {X Y Z : NomCat.{a, u} 𝔸} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

theorem congr_apply {X Y : NomCat.{a, u} 𝔸} {f g : X ⟶ Y} (h : f = g) (x : X.carrier) :
    f.toFun x = g.toFun x := by rw [h]

/-! ## Products -/

/-- The one-point nominal set. -/
def unit : NomCat.{a, u} 𝔸 := @NomCat.mk 𝔸 _ PUnit (Nominal.discrete 𝔸 PUnit)

/-- The product of two nominal sets. -/
def prod (X Y : NomCat.{a, u} 𝔸) : NomCat.{a, u} 𝔸 := ⟨X.carrier × Y.carrier⟩

/-- The one-point nominal set is terminal. -/
def isTerminalUnit : IsTerminal (unit : NomCat.{a, u} 𝔸) :=
  IsTerminal.ofUniqueHom (fun _ => mk' (Y := unit) (fun _ => PUnit.unit) fun _ _ => rfl)
    fun _ _ => hom_ext fun _ => rfl

/-- The cone of the product. -/
def prodCone (X Y : NomCat.{a, u} 𝔸) : BinaryFan X Y :=
  BinaryFan.mk (P := prod X Y) (mk' (fun p => p.1) fun _ _ => rfl)
    (mk' (fun p => p.2) fun _ _ => rfl)

/-- The product of the types is the product. -/
def prodLimit (X Y : NomCat.{a, u} 𝔸) : IsLimit (prodCone X Y) where
  lift (s : BinaryFan X Y) := mk' (Y := prod X Y) (fun x => (s.fst.toFun x, s.snd.toFun x))
    fun π x => Prod.ext (s.fst.smul' π x) (s.snd.smul' π x)
  fac _ j := Discrete.recOn j fun j => WalkingPair.casesOn j rfl rfl
  uniq _ _ w := hom_ext fun x =>
    Prod.ext (congr_apply (w ⟨WalkingPair.left⟩) x) (congr_apply (w ⟨WalkingPair.right⟩) x)

instance : CartesianMonoidalCategory (NomCat.{a, u} 𝔸) where
  tensorObj X Y := prod X Y
  tensorUnit := unit
  __ := CartesianMonoidalCategory.ofChosenFiniteProducts
    (⟨_, isTerminalUnit⟩ : LimitCone (Functor.empty.{0} (NomCat.{a, u} 𝔸)))
    fun X Y => ⟨_, prodLimit X Y⟩

section Apply

variable {X Y Z W : NomCat.{a, u} 𝔸}

theorem tensor_carrier (X Y : NomCat.{a, u} 𝔸) : (X ⊗ Y).carrier = (X.carrier × Y.carrier) := rfl

theorem unit_carrier : (𝟙_ (NomCat.{a, u} 𝔸)).carrier = PUnit := rfl

@[simp] theorem fst_apply (p : (X ⊗ Y).carrier) : (fst X Y).toFun p = p.1 := rfl

@[simp] theorem snd_apply (p : (X ⊗ Y).carrier) : (snd X Y).toFun p = p.2 := rfl

@[simp] theorem lift_apply (f : Z ⟶ X) (g : Z ⟶ Y) (z : Z.carrier) :
    (lift f g).toFun z = (f.toFun z, g.toFun z) := rfl

@[simp] theorem whiskerLeft_apply (X : NomCat.{a, u} 𝔸) (f : Y ⟶ Z) (p : (X ⊗ Y).carrier) :
    (X ◁ f).toFun p = (p.1, f.toFun p.2) := rfl

@[simp] theorem whiskerRight_apply (f : Y ⟶ Z) (X : NomCat.{a, u} 𝔸) (p : (Y ⊗ X).carrier) :
    (f ▷ X).toFun p = (f.toFun p.1, p.2) := rfl

@[simp] theorem tensorHom_apply (f : X ⟶ Y) (g : Z ⟶ W) (p : (X ⊗ Z).carrier) :
    (f ⊗ₘ g).toFun p = (f.toFun p.1, g.toFun p.2) := rfl

@[simp] theorem leftUnitor_hom_apply (p : (𝟙_ (NomCat.{a, u} 𝔸) ⊗ X).carrier) :
    (λ_ X).hom.toFun p = p.2 := rfl

@[simp] theorem associator_hom_apply (p : ((X ⊗ Y) ⊗ Z).carrier) :
    (α_ X Y Z).hom.toFun p = (p.1.1, p.1.2, p.2) := rfl

end Apply

/-! ## Sums -/

/-- The empty nominal set. -/
def zero : NomCat.{a, u} 𝔸 := @NomCat.mk 𝔸 _ PEmpty (Nominal.discrete 𝔸 PEmpty)

/-- The sum of two nominal sets. -/
def sum (X Y : NomCat.{a, u} 𝔸) : NomCat.{a, u} 𝔸 := ⟨X.carrier ⊕ Y.carrier⟩

/-- Nominal sets form a distributive category: `PEmpty` is initial and the sum of the types is
the coproduct, in every context. -/
instance distributive : Distributive (NomCat.{a, u} 𝔸) where
  zero := zero
  sum A B := sum A B
  inl A B := mk' (Y := sum A B) Sum.inl fun _ _ => rfl
  inr A B := mk' (Y := sum A B) Sum.inr fun _ _ => rfl
  case {Δ A B C} f g := mk' (X := Δ ⊗ sum A B)
    (fun p => Sum.elim (fun a => f.toFun (p.1, a)) (fun b => g.toFun (p.1, b)) p.2)
    (by
      rintro π ⟨d, a | b⟩
      · exact f.smul' π (d, a)
      · exact g.smul' π (d, b))
  inl_case _ _ := rfl
  inr_case _ _ := rfl
  case_ext hl hr := hom_ext fun p => by
    rcases p with ⟨d, a | b⟩
    · exact congr_apply hl (d, a)
    · exact congr_apply hr (d, b)
  abort {Δ C} := mk' (X := Δ ⊗ zero) (fun p => p.2.elim) fun _ p => p.2.elim
  abort_ext _ _ := hom_ext fun p => p.2.elim

section ApplySum

open Distributive

variable {Δ A B C : NomCat.{a, u} 𝔸}

theorem sum_carrier (A B : NomCat.{a, u} 𝔸) : (A ⊕ₒ B).carrier = (A.carrier ⊕ B.carrier) := rfl

@[simp] theorem inl_apply (a : A.carrier) : (inl A B).toFun a = Sum.inl a := rfl

@[simp] theorem inr_apply (b : B.carrier) : (inr A B).toFun b = Sum.inr b := rfl

@[simp] theorem case_apply (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) (p : (Δ ⊗ (A ⊕ₒ B)).carrier) :
    (case f g).toFun p = Sum.elim (fun a => f.toFun (p.1, a)) (fun b => g.toFun (p.1, b)) p.2 :=
  rfl

@[simp] theorem desc_apply (f : A ⟶ C) (g : B ⟶ C) (z : (A ⊕ₒ B).carrier) :
    (desc f g).toFun z = Sum.elim f.toFun g.toFun z := by
  rcases z with a | b <;> rfl

@[simp] theorem distl_apply (p : (Δ ⊗ (A ⊕ₒ B)).carrier) :
    (distl Δ A B).toFun p =
      Sum.elim (fun a => Sum.inl (p.1, a)) (fun b => Sum.inr (p.1, b)) p.2 := by
  rcases p with ⟨d, a | b⟩ <;> rfl

end ApplySum

end NomCat

end SSA
