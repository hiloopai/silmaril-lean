module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Comparison.Plan.Defs
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly.Comparison

/-! # Native typed comparison for imported SC equational derivations -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native

open LetIter.ProofRelevant.LocallyNameless (HasType)
open LetIter.ProofRelevant.LocallyNameless.TypedEquiv (Deriv Related)
open LetIter.ProofRelevant.Semantics

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat} {β : BoundCtx SCType n}
  {a b : LetIter.LocallyNameless.Tm ν Instr n} {A : SCType}
  {da : HasType Instr Γ β a A} {db : HasType Instr Γ β b A}

/-- Comparison for the exact native typing in every witness.
The uniformity case uses the induction hypothesis on its typed square. -/
theorem compares (d : Deriv (⊥ : Bool) Γ da db) :
    Compares d :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly.compares d

/-- Transport the native comparison back to the exact canonical
endpoints of the imported generator. -/
theorem compares_imported
    (da : LetIter.LocallyNameless.Derivation Instr Γ β a A)
    (db : LetIter.LocallyNameless.Derivation Instr Γ β b A)
    (h : Related (⊥ : Bool) Γ (LetParIter.nativeTyping da) (LetParIter.nativeTyping db))
    (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower (LetParIter.derivation da) γ ρ).MutuallySimulates
      (lower (LetParIter.derivation db) γ ρ) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Native.Assembly.compares_imported
    da db h γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native
