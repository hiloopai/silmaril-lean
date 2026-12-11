module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Partial.Defs
public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured.Execution.Thms
public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Thms
import Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.Partial.Adequacy

/-! Soundness and completeness for finite runs, including absence of a result. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured

universe v w
variable {V L α : Type w} {F : Type v} [DecidableEq V] [DecidableEq L]
variable (m : Model F Part α) (r : Loop.Region V L F) (σ : V → α) (b : L × α)

theorem runs_iff (e : Transfer V L α) : Runs m r σ e ↔ e ∈ r.evalRTL m σ :=
  Proofs.SSA.LambdaRTL.Version.Equivalence.Structured.runs_iff m r σ e

theorem returns_iff : Returns m r σ b ↔ b ∈ r.evalObs m σ := by
  simp only [Returns, runs_iff, Loop.Region.evalObs, Part.map_eq_map, Part.mem_map_iff]

theorem returns_iff_execute : Returns m r σ b ↔ b ∈ execute m r σ := by
  rw [execute_eq_evalObs, returns_iff]

theorem returns_iff_lexical {Γ : Finset V} (s : r.IsSSA Γ) :
    Returns m r σ b ↔ b ∈ r.evalSSA m σ := by
  rw [returns_iff, Loop.Region.evalObs_eq_evalSSA_of_isSSA m s]

/-- Undefined primitives and infinite loops have no finite returning derivation. -/
theorem no_return_iff : (∀ b, ¬ Returns m r σ b) ↔ execute m r σ = Part.none := by
  simp only [returns_iff_execute, Part.eq_none_iff]

theorem returns_versionTop_iff (pairs : m.PairLawful) (ρ : V × ℕ → α) (h : ∀ x, ρ (x, 0) = σ x) :
    Returns m (versionTop r) ρ b ↔ Returns m r σ b := by
  rw [returns_iff_lexical _ _ _ _ (versionTop_isSSA r), versionTop_evalSSA m pairs r σ ρ h, returns_iff]

/-- The acyclic CFG runner has precisely the finite runs of the embedded region. -/
theorem returns_ofAcyclic_iff {V L F α : Type} [DecidableEq V] [DecidableEq L]
    (m : Model F Part α) (r : Region V L F) (σ : V → α) (b : L × α) :
    Returns m (.ofAcyclic r) σ b ↔ b ∈ Equivalence.execute m r σ := by
  rw [returns_iff, Loop.Region.evalObs_ofAcyclic, Equivalence.execute_eq_evalObs]

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Structured
