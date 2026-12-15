module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Distributive.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Distributive categories, by universal property

`V` is a category with chosen finite products (Mathlib's `CartesianMonoidalCategory`, whose
interface is the universal property of the product: `fst`, `snd`, `lift`, `hom_ext`).

`Distributive V` adds finite coproducts that are stable under product with a parameter.  The
axioms are the universal property itself, stated in a context `Δ`:

* `Δ ⊗ (A ⊕ₒ B)`, with the maps `Δ ◁ inl` and `Δ ◁ inr`, is a coproduct of `Δ ⊗ A` and `Δ ⊗ B`;
* `Δ ⊗ 𝟘` is initial.

There is no distributivity isomorphism in the signature.  It is derivable (`Distributive.distrib`
below is its inverse direction), but nothing in the development unfolds it.
-/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

section Whisker

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- Two right whiskerings compose.  Mathlib's `simp` set expands `(f ≫ g) ▷ W`; the files of
this development remove that rule and use this one instead, so that context maps stay in the
form `u ▷ A` that the laws of an indexed Freyd category mention. -/
@[reassoc]
theorem whiskerRight_comp_whiskerRight {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) (W : V) :
    f ▷ W ≫ g ▷ W = (f ≫ g) ▷ W :=
  (comp_whiskerRight f g W).symm

end Whisker

/-- Pairing the first projection with a function of the second is a left whiskering. -/
theorem lift_fst_snd_comp {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    {X Y Z : V} (f : Y ⟶ Z) : lift (fst X Y) (snd X Y ≫ f) = X ◁ f := by
  ext <;> simp

/-- Pairing a function of the first projection with the second is a right whiskering. -/
theorem lift_fst_comp_snd {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
    {X Y Z : V} (f : X ⟶ Z) : lift (fst X Y ≫ f) (snd X Y) = f ▷ Y := by
  ext <;> simp

/-- Finite coproducts stable under products, given by their universal property in a context. -/
class Distributive (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] where
  /-- the initial object -/
  zero : V
  /-- binary coproduct -/
  sum : V → V → V
  inl (A B : V) : A ⟶ sum A B
  inr (A B : V) : B ⟶ sum A B
  /-- copairing in a context `Δ` -/
  case {Δ A B C : V} (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) : Δ ⊗ sum A B ⟶ C
  inl_case {Δ A B C : V} (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) : Δ ◁ inl A B ≫ case f g = f
  inr_case {Δ A B C : V} (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) : Δ ◁ inr A B ≫ case f g = g
  /-- uniqueness of copairing: the two injections are jointly epic, in every context -/
  case_ext {Δ A B C : V} {h h' : Δ ⊗ sum A B ⟶ C}
    (hl : Δ ◁ inl A B ≫ h = Δ ◁ inl A B ≫ h') (hr : Δ ◁ inr A B ≫ h = Δ ◁ inr A B ≫ h') : h = h'
  /-- the map out of `Δ ⊗ 𝟘` -/
  abort {Δ C : V} : Δ ⊗ zero ⟶ C
  /-- `Δ ⊗ 𝟘` is initial -/
  abort_ext {Δ C : V} (h h' : Δ ⊗ zero ⟶ C) : h = h'

@[inherit_doc] scoped infixr:30 " ⊕ₒ " => Distributive.sum

@[inherit_doc] scoped notation "𝟘_ " V:arg => Distributive.zero (V := V)

namespace Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [reassoc (attr := simp)] inl_case inr_case

/-- η for the coproduct in a context. -/
@[simp]
theorem case_eta {Δ A B C : V} (h : Δ ⊗ (A ⊕ₒ B) ⟶ C) :
    case (Δ ◁ inl A B ≫ h) (Δ ◁ inr A B ≫ h) = h :=
  case_ext (by simp) (by simp)

/-- Copairing is natural in the target. -/
theorem case_comp {Δ A B C D : V} (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) (k : C ⟶ D) :
    case f g ≫ k = case (f ≫ k) (g ≫ k) :=
  case_ext (by simp) (by simp)

/-- Copairing is natural in the context. -/
theorem whiskerRight_case {Δ' Δ A B C : V} (u : Δ' ⟶ Δ) (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    u ▷ (A ⊕ₒ B) ≫ case f g = case (u ▷ A ≫ f) (u ▷ B ≫ g) :=
  case_ext (by simp [whisker_exchange_assoc]) (by simp [whisker_exchange_assoc])

@[reassoc (attr := simp)]
theorem lift_inl_case {Γ Δ A B C : V} (u : Γ ⟶ Δ) (v : Γ ⟶ A) (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    lift u (v ≫ inl A B) ≫ case f g = lift u v ≫ f := by
  rw [← lift_whiskerLeft_assoc, inl_case]

@[reassoc (attr := simp)]
theorem lift_inr_case {Γ Δ A B C : V} (u : Γ ⟶ Δ) (v : Γ ⟶ B) (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    lift u (v ≫ inr A B) ≫ case f g = lift u v ≫ g := by
  rw [← lift_whiskerLeft_assoc, inr_case]

/-- A copairing of two maps reindexed along the same context map is a reindexed copairing.
This is `whiskerRight_case` read from right to left; it is the direction `simp` uses. -/
@[simp]
theorem case_whiskerRight_comp {Δ' Δ A B C : V} (u : Δ' ⟶ Δ) (f : Δ ⊗ A ⟶ C) (g : Δ ⊗ B ⟶ C) :
    case (u ▷ A ≫ f) (u ▷ B ≫ g) = u ▷ (A ⊕ₒ B) ≫ case f g :=
  (whiskerRight_case u f g).symm

@[reassoc (attr := simp)]
theorem whiskerRight_abort {Δ' Δ C : V} (u : Δ' ⟶ Δ) :
    u ▷ 𝟘_ V ≫ (abort : Δ ⊗ 𝟘_ V ⟶ C) = abort :=
  abort_ext _ _

/-- A map into `Δ ⊗ 𝟘` followed by `abort` depends only on its `𝟘` component. -/
theorem lift_abort {Γ Δ C : V} (u : Γ ⟶ Δ) (v : Γ ⟶ 𝟘_ V) :
    lift u v ≫ (abort : Δ ⊗ 𝟘_ V ⟶ C) = lift (𝟙 Γ) v ≫ abort := by
  rw [← whiskerRight_abort u, lift_whiskerRight_assoc, Category.id_comp]

/-- Copairing the two injections is the identity (η, in a context). -/
@[simp]
theorem case_snd_inl_inr {Δ A B : V} :
    case (snd Δ A ≫ inl A B) (snd Δ B ≫ inr A B) = snd Δ (A ⊕ₒ B) :=
  case_ext (by simp) (by simp)

/-- An object with a map to `𝟘` admits at most one map to each object. -/
theorem hom_ext_of_zero {Γ C : V} (v : Γ ⟶ 𝟘_ V) (f g : Γ ⟶ C) : f = g := by
  have h : ∀ k : Γ ⟶ C, k = lift (𝟙 Γ) v ≫ fst Γ (𝟘_ V) ≫ k := by intro k; simp
  rw [h f, h g, abort_ext (fst Γ (𝟘_ V) ≫ f) (fst Γ (𝟘_ V) ≫ g)]

theorem comp_abort {Δ C D : V} (k : C ⟶ D) : (abort : Δ ⊗ 𝟘_ V ⟶ C) ≫ k = abort :=
  abort_ext _ _

/-- Copairing with no context. -/
def desc {A B C : V} (f : A ⟶ C) (g : B ⟶ C) : A ⊕ₒ B ⟶ C :=
  lift (toUnit _) (𝟙 _) ≫ case (snd _ _ ≫ f) (snd _ _ ≫ g)

@[reassoc (attr := simp)]
theorem inl_desc {A B C : V} (f : A ⟶ C) (g : B ⟶ C) : inl A B ≫ desc f g = f := by
  have h := lift_inl_case (toUnit A) (𝟙 A) (snd _ _ ≫ f) (snd _ _ ≫ g)
  simpa [desc, comp_lift_assoc] using h

@[reassoc (attr := simp)]
theorem inr_desc {A B C : V} (f : A ⟶ C) (g : B ⟶ C) : inr A B ≫ desc f g = g := by
  have h := lift_inr_case (toUnit B) (𝟙 B) (snd _ _ ≫ f) (snd _ _ ≫ g)
  simpa [desc, comp_lift_assoc] using h

/-- The map out of the initial object. -/
def fromZero (C : V) : 𝟘_ V ⟶ C := lift (toUnit _) (𝟙 _) ≫ abort

theorem zero_ext {C : V} (f g : 𝟘_ V ⟶ C) : f = g := hom_ext_of_zero (𝟙 _) f g

end Distributive

/-! ## Additions to `Distributive`: copairing without a context, and the distributivity map -/

namespace Distributive

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

/-- The distributivity map `δ : Δ × (A + B) → Δ × A + Δ × B`: the copairing, in the context `Δ`,
of the two injections. -/
def distl (Δ A B : V) : Δ ⊗ (A ⊕ₒ B) ⟶ (Δ ⊗ A) ⊕ₒ (Δ ⊗ B) :=
  case (inl (Δ ⊗ A) (Δ ⊗ B)) (inr (Δ ⊗ A) (Δ ⊗ B))

end Distributive

end SSA
