module

public import Silmaril.Logic.Smt.NelsonOppen.Purification.Defs
import Silmaril.Logic.Smt.NelsonOppen.Purification.Correctness
import Silmaril.Logic.Smt.NelsonOppen.Purification.Freshness

public section

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k m : Nat} {Γ : Fin k → S} {Δ : Fin m → S}

namespace ScopeExtension

theorem sort_old (e : ScopeExtension Γ Δ) (i : Fin k) : Δ (e.old i) = Γ i :=
  Purification.ScopeExtension.sort_old e i

/-- Restriction reads the original slots of an extended assignment. -/
theorem restrict_eq_old {D : S → Type} (e : ScopeExtension Γ Δ) (ρ : ∀ i, D (Δ i))
    (i : Fin k) : e.restrict ρ i = sort_old e i ▸ ρ (e.old i) :=
  Purification.Freshness.restrict_eq_old e ρ i

theorem old_injective (e : ScopeExtension Γ Δ) : Function.Injective e.old :=
  Purification.Freshness.old_injective e

theorem old_not_mem_fresh (e : ScopeExtension Γ Δ) (i : Fin k) : e.old i ∉ e.fresh :=
  Purification.Freshness.old_not_mem_fresh e i

theorem fresh_nodup (e : ScopeExtension Γ Δ) : e.fresh.Nodup :=
  Purification.Freshness.fresh_nodup e

theorem mem_fresh_or_old (e : ScopeExtension Γ Δ) (j : Fin m) :
    j ∈ e.fresh ∨ ∃ i, e.old i = j :=
  Purification.Freshness.mem_fresh_or_old e j

end ScopeExtension

/-- An input conjunction holds exactly when the assignment extends to a common solution of the
two purified lists in the reducts of the same model. -/
theorem purify_holds_iff (M : FOL.Structure (L.sum R).toFOL)
    (input : List (Literal (L.sum R) Γ)) (ρ : ∀ i, M.carrier (Γ i)) :
    LiteralsHold M input ρ ↔
      ∃ τ, (purify input).extension.restrict τ = ρ ∧ (purify input).Holds M τ :=
  Purification.holds_iff M input ρ

/-- A solution of both side lists restricts to a solution of the original conjunction. -/
theorem holds_of_purify (M : FOL.Structure (L.sum R).toFOL)
    (input : List (Literal (L.sum R) Γ)) (τ : ∀ i, M.carrier ((purify input).scope i))
    (h : (purify input).Holds M τ) : LiteralsHold M input ((purify input).extension.restrict τ) :=
  (purify_holds_iff M input _).2 ⟨τ, rfl, h⟩

end Silmaril.Logic.Smt.NelsonOppen
