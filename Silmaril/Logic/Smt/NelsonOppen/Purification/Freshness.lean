module

public import Silmaril.Logic.Smt.NelsonOppen.Purification.Program

public section

namespace Silmaril.Logic.Smt.NelsonOppen.Purification.Freshness

open Silmaril.Logic.Institution.Examples
open NelsonOppen.ScopeExtension

variable {S : Type} {k m : Nat} {Γ : Fin k → S} {Δ : Fin m → S}

theorem restrict_eq_old {D : S → Type} (e : ScopeExtension Γ Δ) (ρ : ∀ i, D (Δ i))
    (i : Fin k) : e.restrict ρ i = Purification.ScopeExtension.sort_old e i ▸ ρ (e.old i) := by
  induction e with
  | refl => rfl
  | push e s ih => exact ih (fun j => ρ j.succ)

theorem old_injective (e : ScopeExtension Γ Δ) : Function.Injective e.old := by
  induction e with
  | refl => exact fun _ _ h => h
  | push e s ih => exact fun _ _ h => ih (Fin.succ_inj.mp h)

theorem old_not_mem_fresh (e : ScopeExtension Γ Δ) (i : Fin k) : e.old i ∉ e.fresh := by
  induction e with
  | refl => simp [old, fresh]
  | push e s ih =>
    simp only [old, fresh, List.mem_cons, List.mem_map, Fin.succ_ne_zero, Fin.succ_inj,
      false_or, exists_eq_right, ih, not_false_eq_true]

theorem fresh_nodup (e : ScopeExtension Γ Δ) : e.fresh.Nodup := by
  induction e with
  | refl => exact List.nodup_nil
  | push e s ih =>
    rw [fresh, List.nodup_cons]
    refine ⟨?_, ih.map Fin.succ (fun _ _ hn he => hn (Fin.succ_inj.mp he))⟩
    exact fun h => by
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero j hj

theorem mem_fresh_or_old (e : ScopeExtension Γ Δ) (j : Fin m) :
    j ∈ e.fresh ∨ ∃ i, e.old i = j := by
  induction e with
  | refl => exact Or.inr ⟨j, rfl⟩
  | push e s ih =>
    refine Fin.cases (Or.inl (List.mem_cons_self ..)) (fun j => ?_) j
    rcases ih j with h | ⟨i, rfl⟩
    · exact Or.inl (List.mem_cons_of_mem _ (List.mem_map_of_mem h))
    · exact Or.inr ⟨i, rfl⟩

end Silmaril.Logic.Smt.NelsonOppen.Purification.Freshness
