module

public import Silmaril.Semantics.Categories.Freyd.Parallel.Defs
public import Silmaril.Semantics.Elgot.Parallel.Thms

/-! # Ordered Kleisli parallel from a type monad

The order is pointwise on Kleisli arrows. Exchange compares two computations in
one hom-set, with staged pairing below independent branch composition. A
categorical duoidal interchange instead has objects as its four arguments and
is itself a morphism. -/

@[expose] public section

namespace Silmaril.Elgot.OrderedKleisli

open CategoryTheory
open scoped MonoidalCategory

universe u

variable {m : Type u → Type u} [_root_.Monad m]

/-- Staged pairing refines independent composition of each branch. -/
def BindExchange [∀ A : Type u, Preorder (m A)] (P : ParallelPairing m) : Prop :=
  ∀ {A B C D : Type u} (x : m A) (y : m B) (f : A → m C) (g : B → m D),
    (P.pair x y >>= fun p => P.pair (f p.1) (g p.2)) ≤ P.pair (x >>= f) (y >>= g)

/-- The ordered multiplication comparison for a pairing on nested computations. -/
def JoinExchange [∀ A : Type u, Preorder (m A)] (P : ParallelPairing m) : Prop :=
  ∀ {A B : Type u} (x : m (m A)) (y : m (m B)),
    (P.pair x y >>= fun p => P.pair p.1 p.2) ≤ P.pair (joinM x) (joinM y)

/-- Composition is monotone in the computation and its continuation. -/
def BindMonotone [∀ A : Type u, Preorder (m A)] : Prop :=
  ∀ {A B : Type u} {x y : m A} {f g : A → m B},
    x ≤ y → (∀ a, f a ≤ g a) → (x >>= f) ≤ (y >>= g)

/-- Parallel pairing is jointly monotone on results. -/
def PairMonotone [∀ A : Type u, Preorder (m A)] (P : ParallelPairing m) : Prop :=
  ∀ {A B : Type u} {x x' : m A} {y y' : m B},
    x ≤ x' → y ≤ y' → P.pair x y ≤ P.pair x' y'

variable [LawfulMonad m]

local notation "T" => ofTypeMonad m
local notation "J" => Kleisli.Adjunction.toKleisli T

/-- Opt in with `open scoped Silmaril.Elgot.OrderedKleisli` to use pointwise
comparison on the canonical Kleisli homs. -/
scoped instance homPreorder [order : ∀ A : Type u, Preorder (m A)]
    (X Y : Kleisli T) : Preorder (X ⟶ Y) where
  le f g := ∀ x : X.of, (order Y.of).le (f.of x) (g.of x)
  le_refl _ _ := le_rfl
  le_trans _ _ _ hf hg x := le_trans (hf x) (hg x)

/-- Pair Kleisli arrows on separate inputs, retaining both results. -/
def tensor (P : ParallelPairing m) {X Y A B : Type u}
    (f : (J).obj X ⟶ (J).obj Y) (g : (J).obj A ⟶ (J).obj B) :
    (J).obj (X ⊗ A) ⟶ (J).obj (Y ⊗ B) :=
  ⟨TypeCat.ofHom fun p => P.pair (f.of p.1) (g.of p.2)⟩

end Silmaril.Elgot.OrderedKleisli
