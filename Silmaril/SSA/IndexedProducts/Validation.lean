module

public import Silmaril.SSA.IndexedProducts.Diagram
public import Silmaril.SSA.IndexedProducts.TypeComparisons
public import Mathlib.Data.Fintype.Prod

/-! # Finite validation across an indexed interface and a binary interface -/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts.Categorical.Validation

open CategoryTheory

/-- One base sort, with Boolean values. -/
abbrev V : Discrete Unit ⥤ Cat.{0,1} := (Functor.const _).obj (Cat.of Type)
abbrev ρ (_ : Discrete Unit) (_ : Unit) : Type := Bool
abbrev B (_ : Discrete Unit) := typeBinary.{0}
abbrev L (_ : Discrete Unit) : Layout .mixed Type := mixedLayout typeBinary typeIndexed

abbrev bit : Ty Unit := .base ()
abbrev input := bit.product (bit.product bit)
abbrev output := bit.coprod bit

def args : Port .mixed input :=
  ⟨.prod (.indexed (.inr rfl)) (fun _ : Fin 3 => .atom ()), rfl⟩

def exits : Port .mixed output :=
  ⟨.sum (.indexed (.inr rfl)) (fun _ : Fin 2 => .atom ()), rfl⟩

abbrev Selector := Arrow (L ⟨()⟩) (ρ ⟨()⟩) input output

/-- Test the first field. The tag selects the second or third field. -/
def indexed : Selector :=
  ⟨args, exits, ↾(fun x : Fin 3 → Bool => if x 0 then ⟨0, x 1⟩ else ⟨1, x 2⟩)⟩

/-- The incorrect candidate sends the second field to both exits. -/
def candidate (wrong : Bool) : Selector :=
  ⟨.quote .mixed input, .quote .mixed output, ↾(fun x : Bool × Bool × Bool =>
    if x.1 then Sum.inl x.2.1 else Sum.inr (if wrong then x.2.1 else x.2.2))⟩

/-- Exhaustive equality of functions on the eight inputs. -/
def selectorEq : DecidableEq (Bool × Bool × Bool ⟶ Bool ⊕ Bool) :=
  (TypeCat.homEquiv (X := Bool × Bool × Bool) (Y := Bool ⊕ Bool)).decidableEq

def check (wrong : Bool) : Bool :=
  Diagram.validate V ρ B L (𝟙 (Discrete.mk ())) indexed (candidate wrong)
    (X := input) (Y := output) (arrowEq := selectorEq)

theorem accepts : check false = true := by decide +kernel

theorem rejects : check true = false := by decide +kernel

/-- The validated equation holds in every diagram out of the category of types. -/
theorem accepted_valid {D : Type*} [Category* D] (M : Type ⥤ D) :
    ((Diagram.institution V ρ B L D).obj ⟨()⟩).Sat M
      (Diagram.equation V ρ B L (𝟙 _) indexed (candidate false)) :=
  Diagram.validate_sound V ρ B L (𝟙 (Discrete.mk ())) indexed (candidate false)
    (X := input) (Y := output) (arrowEq := selectorEq)
    accepts M

end Silmaril.SSA.IndexedProducts.Categorical.Validation
