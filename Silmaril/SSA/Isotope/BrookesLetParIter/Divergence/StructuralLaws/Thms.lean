module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Defs
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.Comparison

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {a b c : LetParIter.Tm ν Instr n} {A B C : SCType}

/-- Canonical lowering of the two exact endpoints of `LetParIter.Equiv.swap`. -/
theorem lower_swap (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.Typing.swap (.par da db)) γ ρ).MutuallySimulates
      (lower (.par db da) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.lower_swap da db γ ρ

/-- Canonical lowering of the two exact endpoints of `LetParIter.Equiv.assoc`. -/
theorem lower_assoc (da : Parallel.Derivation Instr Γ β a A) (db : Parallel.Derivation Instr Γ β b B)
    (dc : Parallel.Derivation Instr Γ β c C) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.Typing.assoc (.par (.par da db) dc)) γ ρ).MutuallySimulates
      (lower (.par da (.par db dc)) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.lower_assoc da db dc γ ρ

/-- Canonical lowering of the two exact endpoints of `LetParIter.Equiv.unitLeft`. -/
theorem lower_unitLeft (da : Parallel.Derivation Instr Γ β a A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.Typing.dropLeft (.par .unit da)) γ ρ).MutuallySimulates (lower da γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.lower_unitLeft da γ ρ

/-- Canonical lowering of the two exact endpoints of `LetParIter.Equiv.unitRight`. -/
theorem lower_unitRight (da : Parallel.Derivation Instr Γ β a A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.Typing.dropRight (.par da .unit)) γ ρ).MutuallySimulates (lower da γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.lower_unitRight da γ ρ

/-- Canonical lowering of the two exact endpoints of `LetParIter.Equiv.letEta`. -/
theorem lower_letEta (da : Parallel.Derivation Instr Γ β a A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (.let₁ da LetParIter.Typing.newest) γ ρ).MutuallySimulates (lower da γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.StructuralLaws.lower_letEta da γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence
