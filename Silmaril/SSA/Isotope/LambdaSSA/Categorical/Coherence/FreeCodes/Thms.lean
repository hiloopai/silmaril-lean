module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.FreeCodes

/-! # Exact LambdaSSA typing coherence over free type codes -/

public section

universe u v u₁ u₂ v₁ v₂

namespace Silmaril.Isotope.LambdaSSA.Semantics.Categorical

open CategoryTheory CategoryTheory.Limits
open Silmaril.Isotope.LetIter.Semantics.Categorical (TypeModel InstructionModel)

variable {V : Type u₁} {C : Type u₂}
  [Category.{v₁} V] [Category.{v₂} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  (J : V ⥤ C) {κ : Type u} (M : TypeModel (Ty κ) V)
  {Φ : Type v} [HasTy Φ (Ty κ)]

/-- The exact term graph over freely generated types is functional.
The witnesses may select different intermediate types. -/
theorem TypingCoherent.freeCodes [DistributiveFreydCategory J] [InstructionModel J M Φ] :
    TypingCoherent (Φ := Φ) J M :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.FreeCodes.termCoherent M J

/-- The exact region graph over freely generated types is functional at all
inputs and ordered exits. The common typing supplies the entry and row squares
even when nested CFG witnesses select different local label families. -/
theorem RegionTypingCoherent.freeCodes [Iteration C] [ElgotCategory C] [StrongElgotFreydCategory J]
    [InstructionModel J M Φ] : RegionTypingCoherent (Φ := Φ) J M :=
  Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.FreeCodes.regionCoherent M J

end Silmaril.Isotope.LambdaSSA.Semantics.Categorical
