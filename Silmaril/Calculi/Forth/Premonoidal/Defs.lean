module

public import Silmaril.Calculi.Forth.Typed.Defs
public import Silmaril.Semantics.Categories.Thms

/-! # Stack objects and ordered computation arrows for typed dictionary Forth -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal
open Typed CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u v u' v'
variable {A N P T : Type} {C : Type u} [Category.{v} C]
  {V : Type u'} [Category.{v'} V]

/-- A choice of coordinates for each stack cut. The untouched suffix is
on the left of the tensor, as in the contextual semantics of SSA. -/
structure Layout (T : Type) (C : Type u) [Category.{v} C] [MonoidalCategoryStruct C] where
  obj : Shape T → C
  empty : obj [] ≅ 𝟙_ C
  split (i s : Shape T) : obj (i ++ s) ≅ obj s ⊗ obj i

namespace Layout

section Tensor
variable [PremonoidalCategory C] (cell : T → C)

/-- Canonical stack objects require no copying, deletion or symmetry. -/
def stack : Shape T → C
  | [] => 𝟙_ C
  | t :: s => stack s ⊗ cell t

def cut : (i s : Shape T) → stack cell (i ++ s) ≅ stack cell s ⊗ stack cell i
  | [], s => (ρ_ (stack cell s)).symm
  | t :: i, s => (PremonoidalCategory.whiskerRightIso (cut i s) (cell t)).trans
      (α_ (stack cell s) (stack cell i) (cell t))

def tensor : Layout T C := ⟨stack cell, Iso.refl _, cut cell⟩

variable (L : Layout T C) {i o : Shape T}

abbrev Arrow (i o : Shape T) := L.obj i ⟶ L.obj o

/-- Only one factor acts. No interchange law is needed. -/
def frame (s : Shape T) (f : L.Arrow i o) : L.Arrow (i ++ s) (o ++ s) :=
  (L.split i s).hom ≫ L.obj s ◁ f ≫ (L.split o s).inv

/-- Apply exactly the instantiation recorded in a typing derivation. -/
def instantiate {ok : Effect T → Prop}
    (f : ∀ e, ok e → L.Arrow e.input e.output) :
    {i o : Shape T} → Profile ok i o → L.Arrow i o
  | _, _, ⟨e, h, r, .refl _, .refl _⟩ => L.frame r (f e h)

end Tensor

/-- Transport a value representation through a strong premonoidal functor. -/
def lift [MonoidalCategory V] [PremonoidalCategory C] (L : Layout T V)
    (J : Functor V C) [J.StrongPremonoidal] : Layout T C where
  obj i := J.obj (L.obj i)
  empty := (J.mapIso L.empty).trans (Functor.StrongPremonoidal.unitIso (J := J)).symm
  split i s := (J.mapIso (L.split i s)).trans
    (Functor.StrongPremonoidal.tensorIso (J := J) _ _).symm

section Structural
variable [CartesianMonoidalCategory V] (L : Layout T V)

/-- Copy a value. This does not repeat the computation that produced it. -/
def dup (t : T) : L.obj [t] ⟶ L.obj [t, t] :=
  CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) ≫ (L.split [t] [t]).inv

def drop (t : T) : L.obj [t] ⟶ L.obj [] :=
  CartesianMonoidalCategory.toUnit _ ≫ L.empty.inv

end Structural

def swap [MonoidalCategory V] [BraidedCategory V] (L : Layout T V) (a b : T) :
    L.obj [a, b] ⟶ L.obj [b, a] :=
  (L.split [a] [b]).hom ≫ (BraidedCategory.braiding _ _).hom ≫ (L.split [b] [a]).inv

end Layout

variable [PremonoidalCategory C] [HasBinaryCoproducts C] [DistributiveTensor C]
  {S : Spec A P T} {L : Layout T C} {i j o : Shape T}

/-- Literal and primitive arrows operate on their minimal prefix. A flag
is consumed into a choice of two empty stacks. -/
structure Model (S : Spec A P T) (L : Layout T C) where
  lit (a : A) : L.Arrow [] [S.lit a]
  prim (p : P) (e : Effect T) : S.prim p e → L.Arrow e.input e.output
  test (t : T) : S.flag t → (L.obj [t] ⟶ L.obj [] ⨿ L.obj [])

namespace Model
variable (M : Model S L)

/-- The distributor sends the remaining stack to just the selected arm. -/
noncomputable def route {t : T} (h : S.flag t) (i : Shape T) :
    L.obj (t :: i) ⟶ L.obj i ⨿ L.obj i :=
  (L.split [t] i).hom ≫ L.obj i ◁ M.test t h ≫
    (DistributiveTensor.leftIso _ _ _).inv ≫
    coprod.map (L.split [] i).inv (L.split [] i).inv

noncomputable def algebra : Algebra S L.Arrow where
  skip i := 𝟙 (L.obj i)
  seq f g := f ≫ g
  lit a i := L.frame i (M.lit a)
  prim p _ _ h := L.instantiate (M.prim p) h
  branch h f g := M.route h _ ≫ coprod.desc f g

/-- Both branch bodies are certified by the actual dictionary. No iterator
is required for a finite expansion. -/
noncomputable def denote {d : Dictionary A N P} {ws : Code A N P}
    (p : Finite S d ws i o) : L.Arrow i o :=
  p.fold M.algebra

/-- Open calls, including recursive occurrences, use an assignment on
the declared prefix. The assignment is separate from dictionary solving. -/
abbrev Names (L : Layout T C) (sig : Signatures N T) :=
  ∀ n e, sig n = some e → L.Arrow e.input e.output

variable {sig : Signatures N T} (names : Names L sig)

noncomputable def instruction {w : Word A N P} : Instruction S sig w i o → L.Arrow i o
  | .lit a => M.algebra.lit a _
  | .prim h => M.algebra.prim _ h
  | .call h => L.instantiate (names _) h
  | .branch h yes no =>
      M.algebra.branch h (L.instantiate (names _) yes) (L.instantiate (names _) no)

noncomputable def code {i o : Shape T} {ws : Code A N P} : HasType S sig ws i o → L.Arrow i o
  | .nil => 𝟙 _
  | .cons w p => M.instruction names w ≫ code p

end Model
end Silmaril.Calculi.Forth.Premonoidal
