module

public import Silmaril.SSA.Isotope.LambdaSSA.Typing.Defs

/-! # Common exact typing over freely generated types -/

@[expose] public section

universe u

namespace Silmaril.Isotope.LambdaSSA

variable {κ : Type u}

/-- Keep matching type constructors and replace a disagreement by the empty type.
This refines the local types of two derivations of the same unannotated syntax. -/
noncomputable def commonType : Ty κ → Ty κ → Ty κ
  | .base a, .base b => @ite _ (a = b) (Classical.propDecidable _) (.base a) .empty
  | .unit, .unit => .unit
  | .product A B, .product C D => .product (commonType A C) (commonType B D)
  | .coprod A B, .coprod C D => .coprod (commonType A C) (commonType B D)
  | _, _ => .empty

/-- Refine value or label types at their existing de Bruijn positions. -/
noncomputable abbrev commonContext : List (Ty κ) → List (Ty κ) → List (Ty κ) :=
  List.zipWith commonType

end Silmaril.Isotope.LambdaSSA
