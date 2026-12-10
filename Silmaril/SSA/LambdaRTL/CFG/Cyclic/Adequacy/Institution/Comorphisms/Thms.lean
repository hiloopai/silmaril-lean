module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Finite.Institution.Thms
public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Observation.Thms

/-!
# Cyclic normalization as inverse institution comorphisms

Use the common signature inclusion into `CoIns` from the region
development. This changes neither sentence translation nor model reduct.
-/

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy

open CategoryTheory Silmaril.Elgot Silmaril.Semantics.NondeterministicTrace
open Silmaril.SSA.LambdaRTL.Version.Equivalence (inCoIns)

variable (V K : Type) (M : Type → Type) (α : Type)
  [DecidableEq V] [DecidableEq K] [Infinite V]
  [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]

/-- An isomorphism in the category of institutions and comorphisms
for each side of the Kleisli square, with equal composites. -/
theorem blockSquare_coIns (R : M (K × α) → M (K × α) → Prop) :
    inCoIns (Institution.relationComparisonIso V K M α R) ≪≫
        inCoIns ((blocks V K M α).ssaIso R R (fun _ _ => Iff.rfl)) =
      inCoIns ((blocks V K M α).rtlIso R R (fun _ _ => Iff.rfl)) ≪≫
        inCoIns (denotationalIso V K M α R) :=
  congrArg inCoIns (blockSquare V K M α R)

variable {M} {W : Type} [Monoid W]

/-- Inverse comorphisms for primitive executions and relational least
solutions. Use `TraceView.sets` or `TraceView.part` and `Eq` for equations. -/
theorem Paths.square_coIns (E : TraceView M W)
    (Q : E.Observations (K × α) → E.Observations (K × α) → Prop) :
    inCoIns ((Paths.operational E V K α).normalizationIso Q) ≪≫ inCoIns (Paths.ssaIso E V K α Q) =
      inCoIns (Paths.rtlIso E V K α Q) ≪≫ inCoIns ((Paths.denotational E V K α).normalizationIso Q) :=
  congrArg inCoIns (Paths.square E V K α Q)

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy
