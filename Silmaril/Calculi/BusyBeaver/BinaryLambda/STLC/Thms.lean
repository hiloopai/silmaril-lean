module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
public import Silmaril.Prelude.DeBruijnTyped
public import Cslib.Foundations.Relation.Termination
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.STLC.LocallyNameless
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.STLC.Typing

/-! # Simple typing, substitution and full β-normalization

`BetaStep` is the locally closed full β-relation of the BLC semantics, including
reduction under abstractions. Its typing and strong normalization transport
through CSLib at the empty context. De Bruijn substitution also works in open
contexts, with a variable's type supplied by its context entry.
-/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC

open Cslib.LambdaCalculus.LocallyNameless.Stlc (Ty Typing)
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term (open')

variable {Base : Type} {Γ Δ : List (Ty Base)} {t u : Term} {A B : Ty Base}

/-- Every typed term is scoped by its context. -/
theorem hasType_wellScoped (h : HasType Γ t A) : WellScoped Γ.length t := Proofs.wellScoped h

/-- Typing in the empty context implies closure. -/
theorem hasType_closed (h : HasType [] t A) : Closed t := hasType_wellScoped h

/-- A closed term is typable exactly when it has a type in the empty context. -/
theorem closedTypable_iff (h : Closed t) : ClosedTypable Base t ↔ Typable Base t :=
  Proofs.closedTypable_iff h

/-- Renaming along a type-preserving map of indices preserves typing. -/
theorem hasType_rename {ρ : Nat → Nat} (hρ : DeBruijn.TypedRen Γ Δ ρ)
    (h : HasType Γ t A) : HasType Δ (rename ρ t) A := Proofs.rename_typed hρ h

/-- Capture-avoiding substitution preserves typing with the substituted entry removed. -/
theorem hasType_substAt {k : Nat} (h : HasType Γ t B) (hk : Γ[k]? = some A)
    (hu : HasType (Γ.eraseIdx k) u A) : HasType (Γ.eraseIdx k) (substAt t k u) B :=
  Proofs.substAt_typed h hk hu

/-- Substitute for the innermost de Bruijn index. -/
theorem hasType_subst_zero (h : HasType (A :: Γ) t B) (hu : HasType Γ u A) :
    HasType Γ (substAt t 0 u) B := hasType_substAt (k := 0) h rfl hu

/-- On a closed redex, de Bruijn substitution agrees with the semantics' opening operation. -/
theorem toCSLib_subst_zero (ht : WellScoped 1 t) (hu : Closed u) :
    toCSLib (substAt t 0 u) = open' (toCSLib t) (toCSLib u) := Proofs.substAt_zero_open ht hu

/-- The unannotated judgment agrees exactly with CSLib on BLC programs. -/
theorem hasType_nil_iff : HasType [] t A ↔ Typing [] (toCSLib t) A := Proofs.hasType_nil_iff

/-- A full β-contraction preserves the type of a BLC program. -/
theorem betaStep_preserves (step : BetaStep t u) (h : HasType [] t A) : HasType [] u A :=
  Proofs.betaStep_preserves step h

/-- Full β-reachability preserves the type of a BLC program. -/
theorem betaSteps_preserve (steps : BetaSteps t u) (h : HasType [] t A) : HasType [] u A :=
  Proofs.betaSteps_preserve steps h

/-- Every full β-reduction sequence starting from a typed BLC program terminates. -/
theorem strongNormalization (h : HasType [] t A) : Relation.SN BetaStep t :=
  Proofs.strongNormalization h

/-- Leftmost-outermost evaluation halts at a full normal form with the same type. -/
theorem hasType_haltsIn (h : HasType [] t A) :
    ∃ steps result, HaltsIn t steps result ∧ HasType [] result A := Proofs.halts_typed h

/-- Every closed simply typable BLC term halts. -/
theorem closedTypable_halts (h : ClosedTypable Base t) : Halts t :=
  let ⟨_, ht⟩ := h
  let ⟨steps, result, halts, _⟩ := hasType_haltsIn ht
  ⟨steps, result, halts⟩

/-- The closed self-application `λ11` from Appendix A is already in full β-normal form. -/
theorem selfApply_haltsIn : HaltsIn PaperExamples.selfApply 0 PaperExamples.selfApply :=
  Proofs.selfApply_haltsIn

/-- No context and simple type can type the closed self-application. -/
theorem selfApply_untypable : ¬ Typable Base PaperExamples.selfApply := Proofs.selfApply_untypable

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC
