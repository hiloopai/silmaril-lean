module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Finite

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics

/-- The machine's finite projection agrees with the SC denotation on every
complete open word and typed result, for every free and bound environment. -/
theorem completed_lower {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
    {β : BoundCtx SCType n} {t : LetParIter.Tm ν Instr n} {A : SCType}
    (d : Parallel.Derivation Instr Γ β t A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower d γ ρ).completed = LetParIter.denote (ε := Bool) pairing d γ ρ :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.completed_lower d γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence
