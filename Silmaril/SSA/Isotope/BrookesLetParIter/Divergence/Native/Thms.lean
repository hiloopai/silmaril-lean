module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Lowering

/-! # Exact endpoint agreement and the finite projection of native SC lowering -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {t : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}

/-- The two lowerings of an actual exact native derivation produce the same
control type, entry and machine. This equality transports any observation
of the machine at either endpoint of the imported native equation rule. -/
theorem lowerNative_nativeTyping (d : LetIter.LocallyNameless.Derivation Instr Γ β t A)
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    lowerNative (LetParIter.nativeTyping d) γ ρ = lower (LetParIter.derivation d) γ ρ :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.lowerNative_nativeTyping d γ ρ

/-- Finite projection agrees with native SC denotation for every typing
derivation, including subtyping inside continuations and feedback bodies. -/
theorem completed_lowerNative (d : HasType Instr Γ β t A) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lowerNative d γ ρ).completed = denote (ε := Bool) (m := M) d γ ρ :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.completed_lowerNative d γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence
