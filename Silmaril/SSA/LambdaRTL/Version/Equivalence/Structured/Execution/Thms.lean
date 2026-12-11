module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Execution.Defs
public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Thms
import Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.Execution.Adequacy

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

open Silmaril.Elgot

universe v w
variable {V L : Type w} {F : Type v} {M : Type w → Type w} {α : Type w}
variable [DecidableEq V] [DecidableEq L] [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]

/-- Adequacy before hiding stores, for arbitrary effectful exit continuations. -/
theorem exec_eq_bind (m : Model F M α) (r : Loop.Region V L F) {B : Type w}
    (k : Transfer V L α → M B) (σ : V → α) : exec m r k σ = r.evalRTL m σ >>= k :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.exec_eq_bind m r k σ

theorem execute_eq_evalObs (m : Model F M α) (r : Loop.Region V L F) (σ : V → α) :
    execute m r σ = r.evalObs m σ := by
  rw [execute, exec_eq_bind, bind_pure_comp, Loop.Region.evalObs]

theorem execute_eq_evalSSA (m : Model F M α) {r : Loop.Region V L F} {Γ : Finset V}
    (s : r.IsSSA Γ) (ρ : V → α) : execute m r ρ = r.evalSSA m ρ :=
  (execute_eq_evalObs m r ρ).trans (Loop.Region.evalObs_eq_evalSSA_of_isSSA m s ρ)

theorem execute_versionTop (m : Model F M α) (pairs : m.PairLawful)
    (r : Loop.Region V L F) (ρ : V × ℕ → α) :
    execute m (versionTop r) ρ = execute m r (fun x => ρ (x, 0)) := by
  rw [execute_eq_evalSSA m (versionTop_isSSA r), execute_eq_evalObs]
  exact versionTop_evalSSA m pairs r _ ρ (fun _ => rfl)

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured
