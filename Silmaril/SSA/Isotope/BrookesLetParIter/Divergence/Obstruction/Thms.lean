module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Lowering.Thms
public import Silmaril.SSA.Isotope.BrookesLetParIter.Thms
import Silmaril.Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction.Pure

/-! # Boundaries for auditing generated equations on canonical lowering -/

public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Obstruction

open Silmaril.Isotope.LetIter.ProofRelevant.Semantics
open Silmaril.Semantics.Brookes.Divergence

variable {ν : Type} [DecidableEq ν] {Γ : Ctx ν SCType} {n : Nat}
  {β : BoundCtx SCType n} {t : LetParIter.Tm ν Instr n} {A : SCType}

/-- Bottom-effect syntax has a uniform step budget across typed environments.
Every step is silent, and each control either returns or has a silent successor. -/
theorem pure_lower_budget (d : Parallel.Derivation Instr Γ β t A) (h : Parallel.Pure false t) :
    ∃ bound, ∀ (γ : CtxDen Γ) (ρ : BoundDen β),
      let p := lower d γ ρ
      ∃ rank : p.Control → Nat,
        (∀ c, rank c ≤ bound) ∧
        (∀ {c label next}, p.machine.Steps c label next →
          label = .silent ∧ rank next < rank c) ∧
        (∀ c, (∃ a, p.machine.inspect c = .inl a) ∨
          ∃ next, p.machine.Steps c .silent next) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction.pure_lower_budget d h

/-- The purity guard excludes every infinite execution of the canonical lowering. -/
theorem pure_lower_no_infinite (d : Parallel.Derivation Instr Γ β t A) (h : Parallel.Pure false t)
    (γ : CtxDen Γ) (ρ : BoundDen β) (s : Store) :
    ¬ Nonempty ((lower d γ ρ).machine.InfiniteRun (lower d γ ρ).entry s) :=
  Proofs.SSA.Isotope.BrookesLetParIter.Divergence.Obstruction.pure_lower_no_infinite d h γ ρ s

/-- The native guard gives the same exclusion at the exact embedded endpoint. -/
theorem native_pure_lower_no_infinite {a : LetIter.LocallyNameless.Tm ν Instr n}
    (d : LetIter.LocallyNameless.Derivation Instr Γ β a A)
    (h : LetIter.LocallyNameless.Pure false a) (γ : CtxDen Γ) (ρ : BoundDen β) (s : Store) :
    ¬ Nonempty ((lower (LetParIter.derivation d) γ ρ).machine.InfiniteRun
      (lower (LetParIter.derivation d) γ ρ).entry s) :=
  pure_lower_no_infinite (LetParIter.derivation d) (LetParIter.embed_pure h) γ ρ s

/-- Every exact generated equation agrees on the completed projection of both
canonical lowerings, at every typed environment. -/
theorem completed_equiv {u : LetParIter.Tm ν Instr n}
    {d : Parallel.Derivation Instr Γ β t A} {e : Parallel.Derivation Instr Γ β u A}
    (h : LetParIter.Equiv false Γ d e) (γ : CtxDen Γ) (ρ : BoundDen β) :
    (lower d γ ρ).completed = (lower e γ ρ).completed := by
  rw [completed_lower, completed_lower]
  exact sound h γ ρ

end Silmaril.Isotope.BrookesLetParIter.Divergence.Obstruction
